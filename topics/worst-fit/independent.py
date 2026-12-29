"""Finite counterexample searches for the same-order problem, standard library only.

All lengths, denominators and caps are set in main. No code import from the packet.
"""
from collections import Counter
from itertools import combinations_with_replacement


def insert(used, x, p, d):
    # Discard a bin on reaching capacity. It is never usable again.
    if p is None:
        return used if x == d else tuple(sorted((*used, x)))
    u = used[p] + x
    assert u <= d
    rem = used[:p] + used[p+1:]
    return rem if u == d else tuple(sorted((*rem, u)))


def frontier(d, steps):
    # For each pair of sorted lists of nonfull bins keep the minimum
    # 3*WF - 2*comparison across all histories yielding that pair.
    states = {((), ()): 0}
    branches = 0
    tight = []
    for length in range(1, steps + 1):
        nxt = {}
        for (f, c), gap in states.items():
            for x in range(1, d + 1):
                fresh = not f or f[0] + x > d
                g = insert(f, x, None if fresh else 0, d)
                k = gap + 3*fresh
                options = [(c, k)]  # skip
                if not c or c[0] + x > d:
                    options.append((insert(c, x, None, d), k-2))
                else:
                    for j, v in enumerate(c):
                        if v+x > d:
                            break
                        if j == 0 or v != c[j-1]:
                            options.append((insert(c, x, j, d), k))
                for b, h in options:
                    key = (g, b)
                    branches += 1
                    if h < 0:
                        raise AssertionError((d, length, key, h))
                    if h < nxt.get(key, 3*steps+1):
                        nxt[key] = h
        if min(nxt.values()) == 0:
            tight.append(length)
        states = nxt
    print("grid", d, "through length", steps, "branches", branches,
          "last states", len(states), "tight lengths", tight)


def local():
    # Denominator 18, multiplied by two to make epsilon = 1/36.
    # Keep only the least-loaded WF bin. The other bins contribute
    # nonnegative increments and cannot be light.
    size = range(2, 37, 2)
    def measure(f, c, t):
        # Store scaled numerators, with common denominator 2*t - 36.
        den = 2*t - 36
        def credit(z):
            return min(den, max(0, z-(36-t)))
        comp = sum(den+credit(z) for z in c)
        wf = 0
        for w in f:
            if w < 36-t:
                short = [v for v in c if v < t]
                assert len(short) <= 1 and all(v <= w for v in short)
                wf += den * bool(short)
            elif w <= t:
                wf += den + credit(w)
            else:
                wf += 3*den
        return wf-comp

    counts = Counter()
    for n in range(3):
        for c in combinations_with_replacement(size, n):
            if n == 2 and sum(c) <= 36:
                continue
            for x in size:
                options = [('skip', c)]
                if not c or c[0]+x > 36:
                    if x > 12:
                        options.append(('open', (*c, x)))
                else:
                    for i, y in enumerate(c):
                        if y+x <= 36:
                            options.append(('add', (*c[:i], y+x, *c[i+1:])))
                for how, b in options:
                    for s in (19, 21, 23):
                        t = max(s, 37-x) if how == 'open' else s
                        for u in range(0 if not c else 2, t, 2):
                            if 0 < u < 36-t:
                                short = [v for v in c if v < t]
                                if len(short) > 1 or (short and short[0] > u):
                                    continue
                            f = (u,) if u else ()
                            g = (u+x,) if u and u+x <= 36 else (*f, x)
                            old = measure(f, c, t)
                            new = measure(g, b, s)
                            assert new*(t-18) >= old*(s-18), (u, x, c, b, s, t)
                            counts['tested'] += 1
                            counts['decreases'] += int(s < t)
                            counts['light'] += int(0 < u < 36-t)
    print("local", dict(counts))


def sharp():
    # Check forced openings and all final loads on a range of rational
    # parameters. Leave all previous bins in the state in this check.
    num = 0
    for den in range(14, 201, 2):
        h = den//2
        for delta in range(1, (den-1)//12+1):
            f, c = [], []
            for r in range(1, 9):
                items = (h, delta, h, delta, 2*delta, h-delta, h-3*delta)
                for x, j in zip(items, (0, 0, 1, 0, 1, 2, 2)):
                    assert 0 < x <= h
                    if f and min(f) + x <= den:
                        f[f.index(min(f))] += x
                    else:
                        f.append(x)
                    i = (r-1)*3 + j
                    if i == len(c):
                        assert all(v+x > den for v in c)
                        c.append(x)
                    else:
                        c[i] += x
                        assert c[i] <= den
                assert f == [den]*(2*r)
                assert c == [h+2*delta, h+2*delta, den-4*delta]*r
            num += 1
    print("8 sharp blocks for", num, "parameter pairs")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Use assertions")
    local()
    sharp()
    for d, n in ((6, 10), (9, 7), (12, 6)):
        frontier(d, n)
