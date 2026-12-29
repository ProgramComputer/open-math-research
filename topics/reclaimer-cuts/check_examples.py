#!/usr/bin/env python3
"""Check the finite illustrations in paper.tex using exact rational arithmetic.

Each leg is (arrival time, destination, job). None denotes travel or a wait.
Jobs are identified by (pad, index), both zero-based. No libraries required
outside the Python standard library. The all-input proof is in the paper.
"""

from fractions import Fraction as F
from itertools import product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def position(path, t):
    for (t0, x0), (t1, x1) in zip(path, path[1:]):
        if t <= t1:
            return x0 + (x1 - x0) * (t - t0) / (t1 - t0)
    return path[-1][1]  # wait at home after returning


def check(L, s, pads, left, right):
    require(isinstance(s, (int, F)) and s >= 1, "invalid travel speed")
    jobs = {}
    for i, pad in enumerate(pads):
        previous = 0
        for j, (a, b) in enumerate(pad):
            require(previous <= a < b <= L, "bad job order or endpoints")
            jobs[i, j] = (a, b)
            previous = b

    paths = []
    owners = {}
    for side, (home, legs) in enumerate(((0, left), (L, right))):
        path = [(F(0), home)]
        for t, x, job in legs:
            require(isinstance(t, (int, F)) and isinstance(x, int), "inexact leg")
            t0, x0 = path[-1]
            t = F(t)
            require(t > t0 and 0 <= x <= L, "invalid breakpoint")
            if job is None:
                require(x == x0 or abs(x - x0) == s * (t - t0), "travel speed")
            else:
                require(job in jobs and job not in owners, "job identity")
                require((min(x, x0), max(x, x0)) == jobs[job], "partial service")
                require(abs(x - x0) == t - t0, "service speed")
                owners[job] = side
            path.append((t, x))
        require(path[-1][1] == home, "missing return")
        paths.append(path)

    require(jobs.keys() == owners.keys(), "unserved job")
    times = sorted({t for path in paths for t, _ in path})
    # On every interval between consecutive times the gap is affine.
    gaps = [position(paths[1], t) - position(paths[0], t) for t in times]
    require(min(gaps) >= 0, "overtaking")
    return times[-1], gaps, owners


def mandatory_prefix():
    L, s = 200, 20
    pads = [[(190, 199), (199, 200)], [(189, 198)]]

    def ticks(*legs):
        return [(F(t, 20), x, job) for t, x, job in legs]

    left = ticks((199, 199, None), (219, 200, (0, 1)), (419, 0, None))
    right = ticks((11, 189, None), (191, 198, (1, 0)), (193, 200, None),
                  (219, 200, None), (220, 199, None), (400, 190, (0, 0)),
                  (410, 200, None))
    makespan, gaps, owners = check(L, s, pads, left, right)
    require(gaps == [200, 178, 7, 7, 1, 0, 0, 171, 191, 200], "gap table")
    require(makespan == F(419, 20) and set(owners.values()) == {0, 1},
            "comparison schedule")

    # Every prefix assignment with at least one left job, even if right is idle.
    bounds = []
    for cuts in product(*(range(len(pad) + 1) for pad in pads)):
        assigned = [job for pad, cut in zip(pads, cuts) for job in pad[:cut]]
        if assigned:
            U = max(b for _, b in assigned)
            work = sum(b - a for a, b in assigned)
            bounds.append(F(2 * U, s) + F(s - 1, s) * work)
    require(len(bounds) == 5 and min(bounds) == F(567, 20), "prefix bound")
    require(3 * min(bounds) > 4 * makespan, "strict violation")

    only_right = ticks((20, 199, (0, 1)), (200, 190, (0, 0)),
                       (201, 189, None), (381, 198, (1, 0)), (383, 200, None))
    idle, _, _ = check(L, s, pads, [], only_right)
    require(idle == F(383, 20), "idle-left schedule")
    print(f"Mandatory left work: {len(bounds)} cuts, lower bound {min(bounds)}, "
          f"comparison {makespan}, idle-left example {idle}")


def delayed_right():
    pads = [[(0, 4), (4, 6)], [(2, 3)]]
    left = [(4, 4, (0, 0)), (6, 0, None)]
    right = [(2, 6, None), (4, 4, (0, 1)), (5, 2, None),
             (6, 3, (1, 0)), (F(15, 2), 6, None)]
    makespan, _, _ = check(6, 2, pads, left, right)
    require(makespan == F(15, 2), "delayed right")
    print(f"Delayed right: makespan {makespan}")


def sharpness():
    pads = [[(0, 1), (1, 2), (2, 4), (4, 5), (5, 6)], []]
    for s in (1, F(3, 2), 18, 1000):
        q = 1 / F(s)
        left = [(2*q, 0, None), (1+2*q, 1, (0, 0)), (2+2*q, 2, (0, 1)),
                (2+4*q, 4, None), (3+4*q, 5, (0, 3)), (3+9*q, 0, None)]
        right = [(4*q, 2, None), (2+4*q, 4, (0, 2)),
                 (2+5*q, 5, None), (3+5*q, 6, (0, 4))]
        makespan, _, _ = check(6, s, pads, left, right)
        require(makespan == 3 + 9*q, "sharpness schedule")
        print(f"Example 2: s={s}, comparison {makespan}")


if __name__ == "__main__":
    mandatory_prefix()
    delayed_right()
    sharpness()
