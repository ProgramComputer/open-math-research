"""Independent exact finite tests. Run with python3 -B independent.py."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from random import Random

VERTICES = tuple(range(6))
PAIRS = tuple(combinations(VERTICES, 2))
TRIPLES = tuple(tuple(PAIRS.index(p) for p in combinations(t, 2))
                for t in combinations(VERTICES, 3))
BLOCKS = tuple({i, (i + 1) % 6, (i + 2) % 6} for i in VERTICES)


def mask(indices):
    return sum(1 << i for i in indices)


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


def independent(candidate, conflicts):
    """Find a largest subset of candidate avoiding the given conflicting pairs."""
    @cache
    def best(current):
        for i in bits(current):
            if conflicts[i] & current:
                skip = best(current ^ (1 << i))
                take = best(current & ~(conflicts[i] | (1 << i))) | (1 << i)
                return max(skip, take, key=int.bit_count)
        return current

    return best(candidate)


def simple():
    """Test the hardest c for every graph and tabulate a(0),...,a(6)."""
    tri = [mask(t) for t in TRIPLES]
    covers = [0] * (1 << len(PAIRS))
    ramsey = [k for k in range(7)]
    count = 0
    for g in range(len(covers)):
        conflicts = [0] * len(PAIRS)
        tt = [t for t in tri if g & t == t]
        if tt:
            covers[g] = 1 + min(covers[g ^ (1 << i)] for i in bits(tt[0]))
            for t in tt:
                for i in bits(t):
                    conflicts[i] |= t ^ (1 << i)
        else:
            count += 1
            adjacent = [0] * 6
            for i in bits(g):
                u, v = PAIRS[i]
                adjacent[u] |= 1 << v
                adjacent[v] |= 1 << u
            for k in range(1, 7):
                a = independent((1 << k) - 1, adjacent).bit_count()
                ramsey[k] = min(ramsey[k], a)
        c = g.bit_count() - independent(g, conflicts).bit_count()
        assert 72 * (c - covers[g]) >= c * c
    print("PASS simple graphs", len(covers), "triangle-free", count, "a", ramsey)
    return ramsey


def clocks():
    """Equal rates 1/3. Enumerate every order of the shared clocks exactly."""
    outcomes = Counter()
    for order in permutations(VERTICES):
        winners = tuple(next(i for i in order if v in BLOCKS[i]) for v in VERTICES)
        outcomes[winners] += 1
    for i, block in enumerate(BLOCKS):
        for u, v in combinations(block, 2):
            wins = sum(n for w, n in outcomes.items() if w[u] == w[v] == i)
            union = sum(u in other or v in other for other in BLOCKS)
            assert wins * union == 720 and 5 * wins >= 720
    print("PASS clocks", sum(outcomes.values()), "orders", len(outcomes), "assignments")
    return outcomes


def unequal_clocks():
    """Three sets, four vertices and three private clocks. Rates in sixths."""
    sets = [{0, 1, 2}, {1, 2, 3}, {0, 2, 3}]
    rates = [3, 2, 1]
    for v in range(4):
        missing = 6 - sum(rate for block, rate in zip(sets, rates) if v in block)
        if missing:
            rates.append(missing)
            sets.append({v})
    orders = Counter()
    for order in permutations(range(len(sets))):
        mass = Fraction(1)
        remaining = sum(rates)
        for i in order:
            mass *= Fraction(rates[i], remaining)
            remaining -= rates[i]
        winner = tuple(next(i for i in order if v in sets[i]) for v in range(4))
        orders[winner] += mass
    assert sum(orders.values()) == 1
    for i, block in enumerate(sets):
        for u in block:
            wins = sum(pr for w, pr in orders.items() if w[u] == i)
            assert wins == Fraction(rates[i], 6)
        for u, v in combinations(block, 2):
            both = sum(pr for w, pr in orders.items() if w[u] == w[v] == i)
            shared = sum(r for b, r in zip(sets, rates) if u in b and v in b)
            assert both == Fraction(rates[i], 12 - shared)
            assert both >= Fraction(rates[i], 12 - rates[i])
    print("PASS unequal clocks including private rates", rates, "assignments", len(orders))


def test(cap, rng, ramsey, outcomes):
    """Work with individual copies, including unequal weights in the same bundle."""
    copies = tuple(i for i, w in enumerate(cap) for _ in range(w))
    n = len(copies)
    ground = (1 << n) - 1
    bundles = [tuple(j for j, k in enumerate(copies) if i == k) for i in range(15)]
    triangles = [mask(edges) for t in TRIPLES for edges in product(*(bundles[i] for i in t))]

    @cache
    def cost(g):
        for t in TRIPLES:
            if g & mask(t) == mask(t):
                return min(cap[i] + cost(g ^ (1 << i)) for i in t)
        return 0

    t = cost(mask(i for i, w in enumerate(cap) if w))
    scale = 192
    f = [scale] * n
    for i in rng.sample(range(n), n):
        minimum = max([0] + [scale - sum(f[j] for j in bits(tr ^ (1 << i)))
                              for tr in triangles if tr >> i & 1])
        f[i] = min(scale, minimum + 8 * rng.choice((0, 0, 1, 2, 3, 4, 6, 9)))
    assert all(sum(f[i] for i in bits(tr)) >= scale for tr in triangles)
    ranked = sorted(range(n), key=lambda i: -f[i])
    assert 2 * t <= n and all(2 * f[ranked[i]] + f[ranked[2*t-1-i]] >= scale
                              for i in range(t))
    D = 2 * sum(f) - scale * t
    assert D >= sum(f[i] for i in ranked[t:]) + sum(max(0, 2*f[i]-scale) for i in ranked[:t])
    b = (t + 1) // 2
    assert 4 * D >= scale * ramsey[b]

    ends = [set(PAIRS[i]) for i in copies]
    cuts = [mask(i for i, e in enumerate(ends) if len(e & set(bits(side))) == 1)
            for side in range(32)]

    def half_crossing(g):
        cut = max((g & cut for cut in cuts), key=int.bit_count)
        assert 2 * cut.bit_count() >= g.bit_count()
        return mask(list(bits(cut))[:(g.bit_count() + 1) // 2])

    Q = half_crossing(mask(ranked[:t]))
    blocks = [mask(i for i, e in enumerate(ends) if e <= block) for block in BLOCKS]
    active = [(tuple(mask(i for i, e in enumerate(ends) if all(w[v] == j for v in e))
                     for j in VERTICES), freq) for w, freq in outcomes.items()]
    points = sorted({0, scale//4} | {z for a in f for z in (a, (scale-a)//2) if 0 < z < scale//4})
    samples = [(z, 0) for z in points[1:-1]]
    samples.extend(((s+z)//2, z-s) for s, z in zip(points, points[1:]))
    spent = 0
    for z, width in samples:
        L = mask(i for i, a in enumerate(f) if a < z)
        H = mask(i for i, a in enumerate(f) if a + 2*z > scale)
        M = ground ^ (L | H)
        p = n - L.bit_count() - t
        spent += (p + H.bit_count()) * width
        conflict = [0] * n
        for tr in triangles:
            if tr & H:
                continue
            assert (tr & M).bit_count() >= 2
            if tr & L:
                i, j = bits(tr & M)
                conflict[i] |= 1 << j
                conflict[j] |= 1 << i

        def choose(q):
            for i in bits(q):
                assert all(not (conflict[i] & conflict[j] & q)
                           for j in bits(q & conflict[i]))
            claim = independent(q, conflict)
            assert all(tr & (claim | L) != tr for tr in triangles)
            assert claim.bit_count() >= ramsey[q.bit_count()]
            return claim

        assert p >= choose(Q & M).bit_count()
        assert p + (Q & H).bit_count() >= ramsey[b]
        selected = [choose(half_crossing(block & M)) for block in blocks]
        total = 0
        for assigned, freq in active:
            restored = sum(a & s for a, s in zip(assigned, selected))
            assert all(tr & (restored | L) != tr for tr in triangles)
            assert restored.bit_count() <= p
            total += freq * restored.bit_count()
        exact = sum(Fraction(1, sum(ends[i] & block != set() for block in BLOCKS))
                    for claims in selected for i in bits(claims))
        assert exact == Fraction(total, 720)
        assert 5 * exact >= sum(s.bit_count() for s in selected)
    assert spent <= D
    return len(samples), any(len({f[i] for i in g}) > 1 for g in bundles)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    a = simple()
    assignments = clocks()
    unequal_clocks()
    random = Random(343)
    tests = [tuple([0]*15), tuple([2]*15), tuple([1]*15)]
    tests.extend(tuple(random.randrange(3) for _ in PAIRS) for _ in range(253))
    results = [test(cap, random, a, assignments) for cap in tests]
    print("PASS capacity instances", len(results), "unequal-copy cases",
          sum(b for _, b in results), "threshold tests", sum(s for s, _ in results))
