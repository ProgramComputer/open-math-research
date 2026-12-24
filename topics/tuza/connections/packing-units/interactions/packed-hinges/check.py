"""Check the finite local implications used by the two-cover proof.

One word abcd means owner abc, apex a and page bcd. A suffix + means
all three red edges to d are present. Edge names are
sorted. Assertions are part of the checker. No graph order bound is used.
"""

from functools import lru_cache
from pathlib import Path
from string import ascii_letters

if not __debug__:
    raise SystemExit("Use Python without -O")

import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "all-leg"))
from verify import stats, edge, boundary, packed, improves


@lru_cache(None)
def hinge(p):
    return edge(p[0], p[3]) if len(p) == 4 else None


@lru_cache(None)
def legs(p):
    """Allowed hinge targets. For a private four-clique this includes the whole owner."""
    return frozenset((edge(p[0], p[1]), edge(p[0], p[2]))) if len(p) == 4 else packed(p)


@lru_cache(None)
def red(p):
    return frozenset(edge(a, p[3]) for a in (p[1:3] if len(p) == 4 else p[:3]))


def valid(P, R):
    """Only necessary restrictions, also for initial segments of a configuration."""
    stats["trials"] += 1
    B, L, H = set(), set(), set()
    R = set(R)
    for p in P:
        assert len(set(p[:4])) == 4
        if B & packed(p):
            return False
        B.update(packed(p))
        if len(p) == 4:
            L.update(legs(p))
        R.update(red(p))
        if hinge(p):
            H.add(hinge(p))
    if R & (B | H) or any(edge(p[1], p[2]) in H for p in P if len(p) == 4):
        return False
    nbr = {x: set() for x in "".join(q[:4] for q in P) + "".join(R)}
    for a, b in R:
        nbr[a].add(b)
        nbr[b].add(a)
    if any(nbr[a] & nbr[b] for a, b in R | L):
        return False
    return not improves(frozenset(B | R), len(P) + 1)


def labels(P, R, extra=""):
    names = set("".join(q[:4] for q in P) + "".join(R) + extra)
    return sorted(names | {next(x for x in ascii_letters if x not in names)})


def owner(P, h):
    return next((q for q in P if h in legs(q)), None)


def add(P, R, h, tail=None, tip=None):
    """Complete a required leg or packed edge of a private four-clique. Its already assigned owner must be reused."""
    old = owner(P, h)
    if old:
        if (
            (len(old) == 4 or not (tail or tip))
            and tail in (None, old[0])
            and tip in (None, old[3])
        ):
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
                # A four-clique needs no oriented choice of its first edge.
                if a == h[0] and not (tail or tip):
                    u = p + "+"
                    if valid(P + (u,), R):
                        yield P + (u,), u


def complete(P, R, edges):
    if not edges:
        yield P
        return
    if edges[0] is None:
        yield from complete(P, R, edges[1:])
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
    (h,) = legs(p) - {hinge(mate(P, p))}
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
            if (
                r
                and P[2][0] == "x"
                and P[3][0] != "x"
                and not any(len(p) > 4 for p in P)
            ):
                continue
            for Q in layer(P, R):
                yield Q, R


def rows():
    names = (HERE.parent / "all-leg" / "atlas.txt").read_text().splitlines()
    allrows = list(atlas())
    found = [(P, R) for P, R in allrows if not any(len(p) > 4 for p in P)]
    more = [(P, R) for P, R in allrows if any(len(p) > 4 for p in P)]
    assert names == [" ".join([str(int(bool(R))), *P]) for P, R in found]
    assert len(found) == 40 and len(more) == 6
    assert all(not R for P, R in more)
    assert [list(P) for P, R in more] == [
        x.split() for x in (HERE / "extra.txt").read_text().splitlines()
    ]
    return dict(enumerate(found + more, 1))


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
                    tag = ("unit" if len(F) > 4 else "out" if F[0] == s else "in", h)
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
    if i > 40:
        return [p for p in P[:2] if not mate(P, p)]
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


def seed():
    T = boundary("vsz")
    for P, _ in add((), frozenset(), "sv"):
        if len(P[0]) == 4:
            continue
        for red in (True, False):
            R = frozenset(["sz"] if red else [])
            if not valid(P, R):
                continue
            for Q in complete(P, R, ["vz"] if red else ["vz", "sz"]):
                if compulsory(Q) & T:
                    continue
                if any(mate(Q, q) for q in Q):
                    continue
                a, c = owner(Q, "vz"), owner(Q, "sz")
                if (
                    c
                    and len(a) == len(c) == 4
                    and a[0] == "v"
                    and c[0] == "s"
                    and a[3] == c[3]
                ):
                    continue
                yield Q, R


def exceptional():
    """Start with an edge from a private four-clique. Handle contacts in the atlas."""
    patterns = list(seed())
    assert patterns == [(("svab+", "zvcb", "zsdb"), frozenset())]
    P, R = patterns[0]
    endings = [V for U in layer(P, R) for V in layer(U, R)]
    assert endings == [P + ("zbea", "zafb"), P + ("zbes",), P + ("zbev",)]
    for V in endings:
        print("special", " ".join(V))
        q = owner(V, "bz")
        assert mate(V, q) and dead(V, R, q)
        for j in (q, mate(V, q)):
            assert not any(possible(V, R, j, TRI))


if __name__ == "__main__":
    exceptional()
    data = rows()
    for i, (P, R) in data.items():
        if i > 40:
            print(i, " ".join(P))
        check(i, P, R)
    expected = {
        "paired heads": 46,
        "mandatory": 2,
        "opposite side tests": 6,
        "fixed connectors": 4,
        "opposite cover indices": 18,
        "funding owners": 28,
    }
    print("46 local rows")
    for key, n in expected.items():
        assert stats[key] == n, (key, stats[key])
        print(key, n)
    print("PASS")
