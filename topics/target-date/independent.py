"""Independent exact checks for PackFirstOrDelay. Python 3.9+, standard library."""

from fractions import Fraction
from functools import lru_cache
from itertools import accumulate, product


def bins(stream, window, cap):
    """An occupied bin is (last possible service date, remaining space).

    Requests are chronological. At every step a bin is feasible exactly
    when the new release precedes its deadline and the new item fits.
    The first item's deadline never changes. We count a bin when opened.
    """
    @lru_cache(None)
    def solve(i, active):
        if i == len(stream):
            return 0
        t, x = stream[i]
        available = [(d, left) for d, left in active if t < d and left >= 1]
        best = 1 + solve(i + 1, tuple(sorted(available + [(t + window, cap - x)])))
        prev = None
        for j, (d, left) in enumerate(available):
            if left >= x and (d, left) != prev:
                nxt = available.copy()
                nxt[j] = (d, left - x)
                best = min(best, solve(i + 1, tuple(sorted(nxt))))
            prev = d, left
        return best

    k = solve(0, ())
    solve.cache_clear()
    return k


@lru_cache(maxsize=60000)
def daily(sizes, capacity):
    if sum(sizes) <= capacity:
        return int(bool(sizes))
    return bins([(0, x) for x in sizes], 1, capacity)


def schedule(stream, window, cap, selective=True):
    dates = {}
    trace = []
    for t, x in stream:
        day = t + window
        for d in sorted(dates):
            if t < d <= day:
                old = dates[d]
                if not selective or daily(old + (x,), cap) == daily(old, cap):
                    day = d
                    break
        dates[day] = dates.get(day, ()) + (x,)
        trace.append(day)
    return trace, sum(daily(s, cap) for s in dates.values())


def lower(n, ties):
    w = n + 1 if ties else 2*n + 1
    cap = 4**(n+1)
    stream, online, offline = [], [], {}
    previous = None
    for i in range(n):
        start = i*w
        late = start + (n-i)*(1 if ties else 2)
        growth = 4**i
        small = start, 2*growth
        extra = late - int(not ties), 3*growth
        large = late, cap-4*growth
        stream += [small, extra, large]
        online += [start+w, start+w, late+w]
        offline[late+1] = [small, large]
        if previous:
            assert previous[0]+w == late+1
            offline[late+1].append(previous)
        previous = extra
    offline[previous[0]+w] = [previous]
    assert sorted(x for bag in offline.values() for x in bag) == sorted(stream)
    for day, bag in offline.items():
        assert all(t < day <= t+w for t, _ in bag)
        assert sum(x for _, x in bag) <= cap
    assert len(offline) == n+1 and sum(x for _, x in stream) > n*cap
    assert all(0 < x <= cap for _, x in stream)
    assert all(a[0] <= b[0] if ties else a[0] < b[0] for a,b in zip(stream, stream[1:]))
    assert schedule(stream, w, cap) == (online, 2*n)
    if n <= 6:
        assert bins(stream, w, cap) == n+1


def small_inputs(w):
    cases = multiple = 0
    worst = Fraction(0)
    for gaps in product(range(4), repeat=4):
        times = list(accumulate((0,) + gaps))
        for sizes in product((1, 3, 4, 6), repeat=5):
            stream = list(zip(times, sizes))
            trace, n = schedule(stream, w, 6)
            m = bins(stream, w, 6)
            used = sorted(set(trace))
            runs = 1 + sum(y >= x + w for x,y in zip(used, used[1:]))
            gap = 2*m-n
            assert m <= n and gap >= runs
            assert n <= 7*gap + 8*len(used)
            assert m < 3000*w*gap
            if n > len(used):
                multiple += 1
            if n*worst.denominator > m*worst.numerator:
                worst = Fraction(n, m)
            cases += 1
    print('window', w, 'cases', cases, 'multi-bin', multiple, 'maximum', worst)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for w in range(2, 6):
        example = [(0,2), (0,1), (0,1)] + [(w-1,2)]*3
        assert bins(example,w,5) == 2
        assert schedule(example,w,5)[1] == 3
        assert schedule(example,w,5,False)[1] == 2
    print('Six requests from the source passed for windows 2 through 5.')
    for n in range(1,129):
        lower(n,True)
        lower(n,False)
    print('Both families passed through 128 groups, direct offline search through 6.')
    for w in (1,2,3,4):
        small_inputs(w)
