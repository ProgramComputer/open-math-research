"""Local implications for the mixed two-leg theorem. Run with python3 -B check.py."""

from pathlib import Path

if not __debug__:
    raise SystemExit("Enable Python assertions")
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "all-leg"))
from verify import (
    edge as e,
    packed,
    legs,
    hinge as h,
    red,
    improves,
    labels,
    owner,
    mate,
    fourth,
    boundary,
    central,
    fringe,
    other,
)
from functools import lru_cache
from itertools import product
from collections import Counter, defaultdict


@lru_cache(50000)
def valid(P, R, F=frozenset()):
    """F lists hinges required to be absent or bases. Never require them to be legs."""
    B = set()
    L = set()
    H = set()
    R = set(R)
    for q in P:
        if B & packed(q):
            return False
        B.update(packed(q))
        L.update(legs(q))
        H.add(h(q))
        R.update(red(q))
    if F & L or R & (B | H):
        return False
    nbr = defaultdict(set)
    for a, b in R:
        nbr[a].add(b)
        nbr[b].add(a)
    if any(nbr[a] & nbr[b] for a, b in R | L):
        return False
    return not improves(frozenset(B | R), len(P) + 1)


def add(P, R, F, g, a=None, x=None):
    if g in F:
        return
    old = owner(P, g)
    if old:
        if a in (None, old[0]) and x in (None, old[3]):
            yield P, old
        return
    for v, z in (g, g[::-1]):
        if a and v != a:
            continue
        for t in labels(P, R, g + (x or "")):
            if t in g:
                continue
            for d in ([x] if x else labels(P, R, g + t)):
                if d in g + t:
                    continue
                q = v + z + t + d
                if valid(P + (q,), R, F):
                    yield P + (q,), q


def layer(P, R, F, H=None):
    if H is None:
        H = list(map(h, P))
    if not H:
        yield P, F
        return
    g = H[0]
    if g in F or owner(P, g):
        yield from layer(P, R, F, H[1:])
        return
    yield from layer(P, R, F | {g}, H[1:])
    for Q, q in add(P, R, F, g):
        yield from layer(Q, R, F, H[1:])


def comp(P):
    return {h(q) for q in P if owner(P, h(q)) and not mate(P, q)}


def code(P, F, g):
    q = owner(P, g)
    if g in comp(P):
        return "!"
    if mate(P, q):
        return "M" if central(P, g) else "L"
    w = owner(P, h(q))
    if not w:
        return "N" if h(q) in F else "?"
    if central(P, h(q)):
        return "O" if w[0] == q[0] else "I"
    if mate(P, w):
        return "K"
    if h(w) in F:
        return "A" if w[0] == q[0] else "B"
    return "u"


def show(P, R, F):
    return " ".join(P) + " / " + " ".join(sorted(R)) + " / " + " ".join(sorted(F))


def shapes():
    start = ("vztx", "szdx")
    R = frozenset(["sv"])
    for P, F in layer(start, R, frozenset()):
        if "sx" in F and "vx" not in F:
            continue
        if not F and owner(P, "vx")[0] == "x" and owner(P, "sx")[0] == "s":
            continue
        for U, Y in layer(P, R, F):
            if comp(U) & boundary("vsz"):
                continue
            yield U, R, Y


def pattern(P, R, F):
    return "".join(code(P, F, g) for g in (["vz", "sz"]))


def grants(P, R, F, side, T):
    """A red request for this fringe, allowing all partners."""
    s, x = side[0], side[3]
    z = other(fringe(P, side), s)
    for v in labels(P, R):
        if v in (z, x, s):
            continue
        Y = R | {e(s, v)}
        U = T | boundary(s + z + v)
        for Q, q in add(P, Y, F, e(v, z), v, x):
            if not comp(Q) & U and valid(Q, Y, F):
                yield Q, Y, F, U


def drop(P, R, F, H, T=boundary("vsz")):
    if not H:
        yield P, R, F, T
        return
    w = owner(P, H[0])
    assert w and central(P, H[0])
    for Q, Y, L, U in grants(P, R, F, mate(P, w), T):
        yield from drop(Q, Y, L, H[1:], U)


def live(P, R, F, w):
    g = fourth(P, w)
    return valid(P, R | {g}, F) or bool(list(add(P, R, F, g)))


def redmoves(P, R, F, p, y, mode, T):
    """Witness at the y-slot of p. D is direct, O is forward, I is reverse.
    In a forward witness the far owner has d on its base, by the atlas.
    In a reverse witness the far owner has apex d, also by the atlas.
    T records the edges of contacts required to avoid compulsory hinges.
    """
    # p = v:xa[d]. y = x or a.
    v, d = p[0], p[3]
    g = e(v, y)

    def ok(Q, Y, T1):
        return valid(Q, Y, F) and not comp(Q) & (T | T1)

    def emit(Q, Y, q, s, z):
        T1 = boundary(q[0] + s + z)
        if ok(Q, Y, T1):
            yield Q, Y, T | T1, q, T1

    if mode == "D":
        if g in comp(P):
            return
        for s in labels(P, R):
            if s in (v, d, y):
                continue
            Y = R | {e(v, s)}
            for Q, q in add(P, Y, F, e(s, y), s, d):
                yield from emit(Q, Y, p, s, y)
        return
    for z in labels(P, R):
        if z in (v, d, y):
            continue
        if mode == "O":
            for Q, q in add(P, R, F, e(v, z), v, y):
                if h(q) != g or mate(Q, q):
                    continue
                for s in labels(Q, R):
                    if s in (v, d, y, z):
                        continue
                    Y = R | {e(v, s)}
                    for U, r in add(Q, Y, F, e(s, z), s, y):
                        if d not in r[1:3]:
                            continue
                        yield from emit(U, Y, q, s, z)
        else:
            for Q, q in add(P, R, F, e(y, z), y, v):
                if h(q) != g or mate(Q, q):
                    continue
                for U, r in add(Q, R, F, e(d, z), d, v):
                    yield from emit(U, R, q, d, z)


P0 = ("vxad",)
F0 = frozenset(["dv"])
R0 = frozenset()


def build(q, Y=R0, P=P0, F=F0, uses=(), T=R0):
    """Repetitions require distinct contacts. Each leg has at most one delegate."""
    if not q:
        yield P, Y, F, T, uses
        return
    for Q, R, T1, j, u in redmoves(P, Y, F, P0[0], q[0], q[1], T):
        if any(
            (j == i and u == t)
            or (h(i) == h(j) and i != j and i not in P0 and j not in P0)
            for i, t in uses
        ):
            continue
        yield from build(q[2:], R, Q, F, uses + ((j, u),), T1)


def ask(P, R, F, T, u):
    """Try every activation of the second slot of the opposite direct owner."""
    i, t = u
    x = i[0]
    z = next(l for l in i[1:3] if e(x, l) in t)
    C = owner(P, e("d", z))
    (other_leg,) = legs(C) - {e("d", z)}
    y = other(other_leg, "d")
    for m in "DOI":
        for Q, Y, T1, j, u1 in redmoves(P, R, F, C, y, m, T):
            yield Q, Y, T1, m


def check_atlas():
    rows = list(shapes())
    assert [
        pattern(*row) for row in rows
    ] == "NN NL NA NO NM NB AL OL Au Ou LA LO MM Mu II".split()
    for i, (P, R, F) in enumerate(rows, 1):
        print(i, pattern(P, R, F), show(P, R, F).rstrip())
        for j in range(2):
            q = P[j]
            g = q[0] + "z"
            assert g in legs(q)
            # The non-free side of row 6 sees the apex prescribed by
            # the free target of its hinge. A and O see the far base.
            if code(P, F, g) in "AO":
                assert owner(P, h(q))[3] in P[1 - j][1:3]
            if code(P, F, g) == "B":
                assert owner(P, h(q))[3] == P[1 - j][0]
            if code(P, F, g) == "I":
                assert owner(P, h(q))[3] == P[1 - j][0]
        if i in (9, 10, 14):
            assert P[3] == "xsbv" and h(P[3]) == h(P[0]) and "sx" in comp(P)
        if i in (9, 10):
            assert owner(P, h(P[3]))[3] == "d"
        # Every charged O or I has its hinge paid in both covers.
        for q in P:
            if not mate(P, q) and central(P, h(q)):
                w = owner(P, h(q))
                assert not live(P, R, F, w)
                assert not any(drop(P, R, F, [h(q)]))
        if i == 14:
            assert not live(P, R, F, P[0]) and not any(drop(P, R, F, ["vz"]))
        if i == 13:
            assert not any(drop(P, R, F, ["vz", "sz"]))
            for w, q in [(P[0], P[1]), (P[1], P[0])]:
                g = fourth(P, w)
                assert not valid(P, R | {g}, F)
                for U, p in add(P, R, F, g):
                    assert not live(U, R, F, q)
                    assert not any(drop(U, R, F, [q[0] + "z"]))


def check_slots():
    for m, n in product("DOI", repeat=2):
        t = "x" + m + "a" + n
        both = list(build(t))
        twice = list(build(t + "x" + m))
        assert not twice or m == n == "I"
        print(
            "slot modes", m + n, "both active", len(both), "first repeated", len(twice)
        )
    c = Counter()
    for P, R, F, T, uses in build("xIxIaI"):
        c["cases"] += 1
        for Q, Y, T1, m in ask(P, R, F, T, uses[0]):
            c["first partner also active"] += 1
            assert not any(ask(Q, Y, F, T1, uses[1]))
    assert c["cases"] == 8
    print("reverse exceptions", c["cases"], "both partners also active", 0)


if __name__ == "__main__":
    check_atlas()
    check_slots()
    print("PASS")
