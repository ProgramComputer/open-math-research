"""Exact pair pruning diagnostic for sum w_j sqrt(C_j). Run with Python 3.10+."""
from functools import cache
from math import isqrt
from random import Random
import sys

SCALE = 1 << 64


def pair(a, x, b, y):
    """Return the old and proposed tests for (a,x) preceding (b,y)."""
    if a <= b:
        return x*b > y*a, x*b > y*a  # Smith ratios are distinct here
    if x <= y:
        return False, False
    d = x - y
    h = x*x*a - d*d*(a+b) - y*y*b
    k = 4*d*d*y*y*b*(a+b)
    if (h >= 0 and k == h*h) or x*x*b**3 == y*y*a**3:
        raise ArithmeticError("threshold tie in sample")
    strict = h < 0 or k > h*h
    old = x*x*b**3 >= y*y*a**3
    if old and not strict:
        raise ArithmeticError("Theorem 3 threshold failed strict adjacency")
    return old, strict


def constraints(jobs):
    old, new = [0]*len(jobs), [0]*len(jobs)
    for i, first in enumerate(jobs):
        for j, second in enumerate(jobs):
            if i != j:
                for edges, precedes in zip((old, new), pair(*first, *second)):
                    if precedes:
                        edges[i] |= 1 << j
    for edges in (old, new):
        for row in edges:
            for j, successors in enumerate(edges):
                if row >> j & 1 and successors & ~row:
                    raise ArithmeticError("indirect pair omitted from direct count")
    return old, new


def solve(jobs, edges):
    """From each reachable subset remove a maximal job as the final job."""
    @cache
    def visit(mask):
        if not mask:
            return 0, 0, ()
        t = sum(p for i, (p, _) in enumerate(jobs) if mask >> i & 1)
        r = isqrt(t * SCALE**2)
        candidates = []
        for i, (_, w) in enumerate(jobs):
            if mask >> i & 1 and not (mask & edges[i]):
                lo, hi, order = visit(mask ^ (1 << i))
                candidates.append((lo + w*r, hi + w*(r+1), order + (i,)))
        candidates.sort()
        if not candidates or (len(candidates) > 1 and candidates[0][1] >= candidates[1][0]):
            raise ArithmeticError("cycle or unresolved objective comparison")
        return candidates[0]

    result = visit((1 << len(jobs)) - 1)
    count = visit.cache_info().currsize
    visit.cache_clear()
    return result, count


def compare(jobs):
    old, new = constraints(jobs)
    opt, before = solve(jobs, old)
    other, after = solve(jobs, new)
    if opt != other or after > before:
        raise ArithmeticError("pruned solutions disagree")
    return opt, [sum(row.bit_count() for row in e) for e in (old, new)] + [before, after]


def main():
    if sys.argv[1:] not in ([], ["--orders"]):
        raise SystemExit("usage: pair_orders.py [--orders]")
    emit = bool(sys.argv[1:])
    if not emit:
        print("ratio cap, n, old pairs, new pairs, added, old states, new states, unpruned states")
    for bound in (125000, 200000, 800000):
        rng = Random(13046188)
        totals = {12: [0]*5, 20: [0]*5}
        for _ in range(25):
            ratios = rng.sample(range(100000, bound+1), 20)
            times = [rng.randint(1, 100) for _ in ratios]
            jobs = [(p, p*r) for p, r in zip(times, ratios)]
            for n, total in totals.items():
                opt, data = compare(jobs[:n])
                if emit:
                    print(n, *(v for job in jobs[:n] for v in job), *opt[2])
                checked = 0
                if n == 12:
                    exact, checked = solve(jobs[:n], [0]*n)
                    if opt != exact or checked != 1 << n:
                        raise ArithmeticError("unpruned solution disagrees")
                total[:] = [a+b for a, b in zip(total, data+[checked])]
        for n, (a, b, old, new, full) in totals.items():
            if not emit:
                print(bound, n, a, b, b-a, old, new, full or "skipped")


if __name__ == "__main__":
    main()
