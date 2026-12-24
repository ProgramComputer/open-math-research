"""Join actual contact templates at a free owner. Python 3.10+, no input."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from string import ascii_letters

if not __debug__:
    raise SystemExit("Enable assertions")


def edge(a, b):
    assert a != b
    return min(a, b) + max(a, b)


def triangle(t):
    return frozenset(edge(a, b) for a, b in combinations(t, 2))


def placements(known, num):
    """Every injection of num names, up to the order of first appearance."""
    if not num:
        yield ""
        return
    for name in known:
        for tail in placements(known.replace(name, ""), num - 1):
            yield name + tail


def extensions(vertices, num):
    names = "".join(v for v in ascii_letters if v not in vertices)[:num]
    assert len(names) == num
    for k in range(num + 1):
        for positions in combinations(range(num), k):
            for old in placements("".join(sorted(vertices)), num - k):
                a, b = iter(names), iter(old)
                yield "".join(next(a) if i in positions else next(b) for i in range(num))


@lru_cache(20000)
def larger(edges, target):
    """Exact packing witness via disjoint edge masks, no graph-size bound."""
    nbr = defaultdict(set)
    for a, b in edges:
        nbr[a].add(b)
        nbr[b].add(a)
    faces = [triangle(a+b+c) for a, b in sorted(edges) for c in sorted(nbr[a] & nbr[b]) if b < c]
    masks = {e: 1 << i for i, e in enumerate(sorted(edges))}
    ts = [sum(masks[e] for e in t) for t in faces]

    def choose(pool, k):
        if k == 0:
            return ()
        if len(pool) < k:
            return
        bits = 0
        for i in pool:
            bits |= ts[i]
        if bits.bit_count() < 3*k:
            return
        while len(pool) >= k:
            j = pool.pop()
            w = choose([i for i in pool if not (ts[i] & ts[j])], k-1)
            if w is not None:
                return w + (j,)
    witness = choose(list(range(len(ts))), target)
    if witness is None:
        return False
    used = set()
    for i in witness:
        tri = faces[i]
        assert len(tri) == 3 and triangle(set("".join(tri))) == tri
        assert tri <= edges and tri.isdisjoint(used)
        used.update(tri)
    assert len(used) == target*3
    return True


def normal(w):
    a, b, c, d = w
    return a + edge(b, c) + d


@lru_cache(30000)
def feasible(words, connectors, protected, free=frozenset(['dv'])):
    packed, reds, legs = set(), set(connectors), {}
    hinges = {}
    for w in words:
        v, x, a, d = w
        assert len(set(w)) == 4
        t = triangle(w[:3])
        if not packed.isdisjoint(t):
            return False
        packed |= t
        for y in (x, a):
            reds.add(edge(d, y))
            legs[edge(v, y)] = w
        hinges[w] = edge(v, d)
    # The reverse-slot test always uses vd as its free hinge.
    if not free.isdisjoint(legs) or not reds.isdisjoint(packed | set(hinges.values())):
        return False
    for w, g in hinges.items():
        if g in protected and g in legs and legs.get(hinges[legs[g]]) != w:
            return False
    nbr = defaultdict(set)
    for x, y in reds:
        nbr[x].add(y)
        nbr[y].add(x)
    if any(nbr[x] & nbr[y] for x, y in reds.union(legs)):
        return False
    return not larger(frozenset(packed | reds), len(words) + 1)


def join(state, p, y, mode):
    """Attach a whole direct, forward or reverse contact at the specified slot."""
    words, connectors, protected, history = state
    v, _, _, d = p
    assert p in words and y in p[1:3] and edge(v, d) == "dv"
    vertices = set("".join(words))
    # Extra names may coincide with the other leg endpoint if consistent.
    for names in extensions(vertices, 2 if mode == "D" else 3):
        if set(names) & {v, y, d}:
            continue
        if mode == "D":
            s, t = names
            payer, far, z = p, normal(s + y + t + d), y
        elif mode == "O":
            z, t, s = names
            payer, far = normal(v+z+t+y), normal(s+z+d+y)
        else:
            z, t, b = names
            payer, far = normal(y+z+t+v), normal(d+z+b+v)
        ends = edge(payer[0], far[0])
        tri = triangle(ends+z)
        new = (words | {payer, far}, connectors | {ends}, protected | tri)
        if feasible(*new):
            yield new + (history + ((tri, payer, far, z),),)


def partner(state, number, mode):
    tri, payer, far, z = state[3][number]
    other, = set(far[1:3]) - {z}
    assert far[0] == "d" and far[3] == "v"
    yield from join(state, far, other, mode)


if __name__ == "__main__":
    p = normal("vxad")
    first = (frozenset([p]), frozenset(), frozenset(), ())
    for m, n in product("DOI", repeat=2):
        both = repeated = 0
        for u in join(first, p, "x", m):
            for w in join(u, p, "a", n):
                both += 1
                for q in join(w, p, "x", m):
                    if q[3][0][0] == q[3][2][0] or q[3][0][1] != q[3][2][1]:
                        continue  # one kept payer per hinge
                    repeated += 1
                    assert m == n == "I"
        print(m+n, "two active", both, "first repeated", repeated)
    # Change the construction order. Test every use of the other slot at
    # both forced direct partners. A joint use would contradict the proof.
    repeated = 0
    first_extra = Counter()
    reused = 0
    for u in join(first, p, "x", "I"):
        for w in join(u, p, "x", "I"):
            if w[3][0][0] == w[3][1][0] or w[3][0][1] != w[3][1][1]:
                continue
            for q in join(w, p, "a", "I"):
                repeated += 1
                for m in "DOI":
                    for s in partner(q, 0, m):
                        first_extra[m] += 1
                        reused += int(any(s[3][-1][0] == h[0] for h in q[3]))
                        for n in "DOI":
                            assert next(partner(s, 1, n), None) is None
    assert repeated == 8
    print("reverse cases", repeated, "one extra slot", sorted(first_extra.items()),
          "both extra slots", 0)
    print("first extra uses already placed contact", reused)
    print("PASS")
