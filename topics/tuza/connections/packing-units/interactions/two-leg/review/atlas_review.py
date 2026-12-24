"""Independent red contact check. Uses only the companion slot_review.py."""
from collections import Counter
from itertools import chain
from slot_review import edge, triangle, normal, extensions, feasible

if not __debug__:
    raise SystemExit("Enable assertions")


def hinge(w):
    return edge(w[0], w[3])


def owner(words, g):
    return next((w for w in words if w[0] in g and set(g) <= set(w[:3])), None)


def partner(words, w):
    t = owner(words, hinge(w))
    if t and owner(words, hinge(t)) == w:
        return t


def central(words, g):
    w = owner(words, g)
    t = w and partner(words, w)
    return t and hinge(t) == g


def fringe(words, w):
    y, = set(w[1:3]) - {partner(words, w)[3]}
    return y


def options(state, g, allow_free=False):
    words, red, protected, free = state
    if owner(words, g):
        yield state
        return
    if allow_free:
        yield words, red, protected, free | {g}
    if g in free:
        return
    for third_tip in extensions(set("".join(words+tuple(red))) | set(g), 2):
        if set(g) & set(third_tip):
            continue
        for directed in (g, g[::-1]):
            w = normal(directed+third_tip)
            q = words + (w,), red, protected, free
            if feasible(*q):
                yield q


def close(state):
    def visit(s, gs):
        if not gs:
            yield s
        else:
            for q in options(s, gs[0], True):
                yield from visit(q, gs[1:])
    yield from visit(state, sorted({hinge(w) for w in state[0]}))


def atlas():
    root = (("vztx", "szdx"), frozenset(["sv"]), triangle("svz"), frozenset())
    # Keep all orientations. The first two words are in head order.
    yield from chain.from_iterable(close(s) for s in close(root))


def live(state, w):
    words, red, protected, free = state
    g = edge(fringe(words, w), fringe(words, partner(words, w)))
    s = words, red | {g}, protected, free
    if feasible(*s):
        yield s
    yield from options(state, g)


def drop(state, g):
    words, red, protected, free = state
    assert central(words, g)
    selected = partner(words, owner(words, g))
    v, z, x = selected[0], fringe(words, selected), selected[3]
    for s, t in extensions(set("".join(words+tuple(red))), 2):
        if {s, t} & {v, z, x}:
            continue
        payer = normal(s+z+t+x)
        found = owner(words, edge(s, z))
        if found and normal(found) != payer:
            continue
        q = (words if found else words+(payer,), red | {edge(v, s)},
             protected | triangle(v+s+z), free)
        if feasible(*q):
            yield q


def check(state):
    words, red, protected, free = state
    types = ""
    for w, p in (words[:2], words[1::-1]):
        g = edge(w[0], "z")
        if hinge(w) in free:
            types += "N"
        elif partner(words, w):
            types += "M" if central(words, g) else "L"
        else:
            q = owner(words, hinge(w))
            same = w[0] == q[0]
            if hinge(q) in free:
                types += "A" if same else "B"
            elif central(words, hinge(w)):
                types += "O" if same else "I"
            else:
                assert not partner(words, q) and owner(words, hinge(q))
                types += "u"
            if types[-1] in "AO":
                assert q[3] == p[2]
            if types[-1] in "BI":
                assert q[3] == p[0]
    for w in words:
        g = hinge(w)
        if not partner(words, w) and central(words, g):
            assert not any(live(state, owner(words, g))) and not any(drop(state, g))
    if types == "MM":
        for w, p in (words[:2], words[1::-1]):
            for u in live(state, w):
                assert not any(live(u, p)) and not any(drop(u, edge(p[0], "z")))
            for u in drop(state, edge(w[0], "z")):
                assert not any(drop(u, edge(p[0], "z")))
    if types in ("Mu", "uM"):
        m = words[types.index("M")]
        assert not any(live(state, m)) and not any(drop(state, edge(m[0], "z")))
    if types in ("Au", "Ou", "uA", "uO"):
        w, p = (words[1], words[0]) if types[0] == "u" else words[:2]
        extra = owner(words, hinge(p))
        assert extra[0] == "x" and hinge(extra) == hinge(w)
        assert not partner(words, p) and not partner(words, extra)
        q = owner(words, hinge(extra))
        assert q[0] == w[0] and q[3] == p[2]
        assert owner(words, edge(p[0], q[3])) == p
    return types


if __name__ == "__main__":
    counts = Counter()
    for state in atlas():
        words, _, _, free = state
        kind = check(state)
        counts[kind] += 1
        print(kind, *words, "free", *sorted(free))
    ordered = "NN NL NA NO NM NB AL OL Au Ou LA LO MM Mu II".split()
    mirrored = [x[::-1] for x in ordered if x[::-1] not in ordered]
    assert counts == Counter(ordered+mirrored)
    print("Ordered contact configurations", sum(counts.values()))
    print("All orientations", *sorted(counts))
    print("Unlisted reflections", *sorted(mirrored))
    print("PASS")
