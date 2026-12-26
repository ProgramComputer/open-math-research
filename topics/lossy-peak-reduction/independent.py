"""Exact spot checks of online peak reduction. Run with Python 3.10 or later."""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from random import Random


@cache
def harmonic(n):
    return sum(Q(1, j) for j in range(1, n + 1))


@cache
def average(B, slots):
    """Sweep the breakpoints of the generalized-average equation."""
    # Below all demands, every slope is one. On crossing d, that term
    # changes from (d - u) to r * (d - u).
    numerator = sum(d for d, r in slots) - B
    denominator = Q(len(slots))
    for d, r in sorted(slots):
        u = numerator / denominator
        if u <= d:
            break
        numerator -= (1 - r) * d
        denominator -= 1 - r
    else:
        raise AssertionError("No root at or below the largest demand")
    assert sum(d - u if d >= u else r * (d - u) for d, r in slots) == B
    return u


def optimum(B, slots, floor):
    """Compute an exact offline optimum without invoking interval averages.

    At cap R, work backwards from zero required terminal charge. Required
    charge at each start is a maximum of affine functions of R. Follow an
    active function alpha-beta*R, with beta positive unless the active
    function is zero. If it exceeds B, its crossing gives a necessary,
    strictly larger cap. Only finitely many affine functions can arise.
    """
    R = max(d for d, r in slots) - B
    if floor:
        R = max(0, R)
    while True:
        alpha = beta = Q(0)
        for d, r in reversed(slots):
            slope = 1 if d >= R else r
            alpha += slope * d
            beta += slope
            requirement = alpha - beta * R
            if requirement > B:
                new_R = (alpha - B) / beta
                assert new_R > R
                R = new_R
                break
            if requirement <= 0:
                alpha = beta = Q(0)
        else:
            # Verify a feasible schedule using the candidate cap.
            b = B
            for d, r in slots:
                b = min(B, b + ((R - d) * r if R > d else R - d))
                assert b >= 0
            return R


def online(B, slots, floor, reset):
    """Return actual purchases and the indices of full starts."""
    n = len(slots)
    D = max(d for d, r in slots)
    b = B
    full = []
    requests = []
    for i, (d, r) in enumerate(slots):
        if b == B:
            full.append(i)
        if reset:
            s = full[-1]
            value = average(B, slots[s:i + 1])
            h = harmonic(n - s)
        else:
            ending_here = max(average(B, slots[j:i + 1]) for j in range(i + 1))
            value = ending_here if i == 0 else max(value, ending_here)
            h = harmonic(n)
        target = D - (D - value) / h
        plan = max(0, target) if floor else target
        assert plan + b >= d, (B, slots, floor, reset, i, b, plan)
        # Compute actual purchases by splitting the two physical branches.
        if plan <= d:
            charged = Q(0)
            used = d - plan
            actual = plan
        else:
            charged = min(B - b, r * (plan - d))
            used = Q(0)
            actual = d + charged / r
            if floor:
                actual = max(0, actual)
        assert actual <= plan
        assert actual + b >= d
        assert not floor or actual >= 0
        b_next = b + charged - used
        assert 0 <= b_next <= B
        # Check the alternative definition used by the specification.
        clipped = max(d - b, min(target, d + (B - b) / r))
        assert actual == (max(0, clipped) if floor else clipped)
        assert b_next == min(B, b - max(d - plan, r * (d - plan)))
        assert b_next == min(B, b - max(d - actual, r * (d - actual)))
        b = b_next
        requests.append(actual)
    return requests, full


def cases():
    for n in range(1, 5):
        for demands in product((-3, 0, 2), repeat=n):
            if max(demands) <= 0:
                continue
            for rates in product((Q(1, 3), Q(1)), repeat=n):
                for B in (Q(0), Q(1, 2), Q(2), Q(9)):
                    yield B, tuple(zip(map(Q, demands), rates))
    # Distinguish the two capacity conventions. Test repeated peaks,
    # extreme efficiencies, negative optima and consecutive resets.
    for B, demands, r in [
        (1, (1, -10, 1), Q(1, 10)),
        (1, (1,) * 32, Q(1, 1000)),
        (100, (1, -1, 1, -1, 1), Q(3, 4)),
        (1, (2, -10**8, -10**8, 2, 2), Q(1, 10**6)),
    ]:
        yield Q(B), tuple((Q(d), r) for d in demands)
    rng = Random(729)
    for _ in range(300):
        n = rng.randint(2, 12)
        demands = [Q(rng.randint(-100, 80), rng.randint(1, 5)) for _ in range(n)]
        demands[rng.randrange(n)] = Q(1)
        slots = tuple((d, Q(1, rng.choice([1, 2, 10, 10**6]))) for d in demands)
        yield Q(rng.randint(0, 50), rng.randint(1, 6)), slots


def check_input_limit():
    """Sensitivity to imposing a different, pre-conversion charge limit."""
    B, D, r = Q(1), Q(101), Q(1, 100)
    slots = ((D, r), (Q(0), r), (D, r), (Q(0), r), (D, r))
    h = harmonic(len(slots))
    for reset in (False, True):
        purchases = []
        b = B
        for i, (d, r) in enumerate(slots):
            assert (i == 0) == (b == B)
            value = average(B, slots[:i + 1]) if reset else max(
                average(B, slots[j:k]) for k in range(1, i + 2) for j in range(k)
            )
            target = D - (D - value) / h
            if d == 0:
                assert target > B
                charge = min(target, B - b)
                purchases.append(charge)
                b += r * charge
            else:
                assert value == 100
                used = min(b, d - target)
                purchases.append(d - used)
                b -= used
        assert h * (D - max(purchases)) == Q(9397, 30000) < Q(1, 3)
        # The offline witness spends a third of the initial energy per peak.
        assert sum(Q(1, 3) for d, _ in slots if d == D) == B


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions for these checks.")
    check_input_limit()
    count = changed = negative = 0
    for B, slots in cases():
        count += 1
        D = max(d for d, r in slots)
        h = harmonic(len(slots))
        starts = []
        for floor in (False, True):
            best = optimum(B, slots, floor)
            if best < 0:
                negative += 1
            for reset in (False, True):
                purchases, full = online(B, slots, floor, reset)
                if reset:
                    starts.append(full)
                assert D - best <= h * (D - max(purchases)), (B, slots, floor, reset)
        changed += starts[0] != starts[1]
    assert negative > 0 and changed > 0
    print(f"PASS: {count} instances, {4 * count} online runs")
    print(f"{changed} reset histories changed with flooring, {negative} negative signed optima")


if __name__ == "__main__":
    main()
