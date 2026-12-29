"""Exact illustrations of the proof, with no third-party packages.

An entry (x,j) means item x. In the comparison packing j = -1 skips
it, j = len(bins) opens a new bin, and any other j specifies a used bin.
Capacities are multiples of 6 and all item sizes are multiples of 6,
so a lift of one unit is strictly within every positive margin.
"""
from collections import Counter
from fractions import Fraction
from random import Random


def actions(loads, x, capacity):
    fits = [j for j, u in enumerate(loads) if u+x <= capacity]
    return [-1] + (fits or [len(loads)])


def update(loads, x, j):
    if j == -1:
        return loads
    if j == len(loads):
        return loads+(x,)
    return loads[:j]+(loads[j]+x,)+loads[j+1:]


def replay(history, capacity):
    f, c, openings, steps = (), (), [], [((), ())]
    for i, (x, j) in enumerate(history):
        assert 0 < x <= capacity and x % 6 == 0
        assert j in actions(c, x, capacity)
        if j == len(c):
            openings.append(i)
        c = update(c, x, j)
        p = f.index(min(f)) if f and min(f)+x <= capacity else len(f)
        f = update(f, x, p)
        assert 2*len(c) <= 3*len(f)
        steps.append((f, c))
    return steps, openings


def potentials(f, c, t, capacity):
    assert capacity < 2*t and 3*t < 2*capacity

    def credit(v):
        if v >= t:
            return 1
        if v <= capacity-t:
            return 0
        return Fraction(v+t-capacity, 2*t-capacity)

    short = [v for v in c if v < t]
    w = 0
    for u in f:
        if u > t:
            w += 3
        elif u >= capacity-t:
            w += 1+credit(u)
        else:
            assert not short or (len(short) == 1 and short[0] <= u)
            w += int(bool(short))
    return w, sum(1+credit(v) for v in c)


def verify(history, capacity, counters):
    steps, openings = replay(history, capacity)
    if not openings:
        return
    end = openings[-1]+1
    a = [capacity//2]*(end+1)
    for i in reversed(range(end)):
        a[i] = a[i+1]
        if i in openings:
            a[i] = max(a[i], capacity-history[i][0])

    for i in reversed(range(1, end)):
        if min(steps[i][0]) <= a[i]:
            continue
        counters["cuts"] += 1
        nf, nc = map(len, steps[i])
        suffix = [(x, j-nc if j >= nc else -1) for x, j in history[i:end]]
        substeps, _ = replay(suffix, capacity)
        for h, (f, c) in enumerate(substeps):
            assert steps[i+h] == (steps[i][0]+f, steps[i+h][1][:nc]+c)
        verify(history[:i], capacity, counters)
        verify(suffix, capacity, counters)
        return

    start = max((i+1 for i in openings if 3*history[i][0] <= capacity),
                default=0)
    counters["pieces"] += 1
    if start:
        counters["small starts"] += 1
    gap = 0
    for i in range(start, end+1):
        f, c = steps[i]
        t = a[i]+1
        w, b = potentials(f, c, t, capacity)
        assert w-b >= gap
        gap = w-b
        if f and min(f) < capacity-t:
            counters["light states"] += 1
    assert 2*len(c)-1 <= b <= w <= 3*len(f)
    assert b > 2*len(c)-1 or w < 3*len(f) or gap > 0


def all_histories(d, n, c=(), history=()):
    if not n:
        yield history
        return
    for x in range(6, 6*d+1, 6):
        for j in actions(c, x, 6*d):
            yield from all_histories(d, n-1, update(c, x, j), history+((x, j),))


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    counts = Counter()
    # Every length-four list on the sixths grid. Include the option to
    # skip and distinguish legal choices between equal-load bins.
    for h in all_histories(6, 4):
        verify(h, 36, counts)
        counts["histories"] += 1
    rng = Random(60312)
    for _ in range(2000):
        h, c = [], ()
        for i in range(rng.randint(5, 40)):
            x = rng.randint(1, 60)*6
            j = rng.choice(actions(c, x, 360))
            h.append((x, j))
            c = update(c, x, j)
        verify(h, 360, counts)
    # d = 1/24 in the notation of the paper.
    h = []
    for r in range(20):
        for x, j in zip((12, 1, 12, 1, 2, 11, 9), (0, 0, 1, 0, 1, 2, 2)):
            h.append((x*6, 3*r+j))
        f, c = replay(h, 144)[0][-1]
        assert f == (144,)*(2*r+2) and c == (84, 84, 120)*(r+1)
    verify(h, 144, counts)
    print(counts["histories"], "exhaustive histories, 2000 seeded histories")
    for name in ("cuts", "pieces", "small starts", "light states"):
        print(name, counts[name])
    print("20 sharp blocks, 40 Worst Fit bins, 60 comparison bins")


if __name__ == "__main__":
    main()
