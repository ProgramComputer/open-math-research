"""Exact independent checks of the bandit example. Run with Python 3.10+."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

A, B, D = STATES = (0, 1, 2)
ACTIONS = (0, 1)
HALF = Q(1, 2)


def check_arm(n, delta):
    # One row per (state, action). Labels of a surviving arm are redrawn.
    rows = {}
    for s, a in product(STATES, ACTIONS):
        if s == D:
            live = delta if a == 0 else 0
        else:
            live = int((s == B) == a)
        rows[s, a] = (live * HALF, live * HALF, 1 - live)
        assert min(rows[s, a]) >= 0 and sum(rows[s, a]) == 1

    # Stationary occupation, equations (4)-(6). The six vertices of each
    # simplex also test the dual upper bound after dropping (5) and (6).
    mass = {sa: HALF if sa in ((A, 0), (B, 1)) else 0 for sa in rows}
    assert sum(mass.values()) == 1 and min(mass.values()) == 0
    assert n * sum(mass[s, 1] for s in STATES) == n // 2
    for t in STATES:
        assert sum(mass[t, a] for a in ACTIONS) == sum(
            mass[sa] * row[t] for sa, row in rows.items())
    for bonus in [Q(i, 16*n) for i in range(n+1)]:
        reward = {sa: (bonus if sa[0] == D else 1) for sa in rows}
        assert 0 <= min(reward.values()) <= max(reward.values()) == 1
        assert sum(mass[sa] * reward[sa] for sa in rows) == 1

    # Multiply in time order without using the two-step live-mass formula.
    two = {}
    for s, a, b in product(STATES, ACTIONS, ACTIONS):
        two[s, a, b] = tuple(sum(rows[s, a][u] * rows[u, b][t]
                                 for u in STATES) for t in STATES)
        assert sum(two[s, a, b]) == 1
        assert min(two[s, a, b]) >= 0
        if a == b == 0:
            assert min(two[s, a, b]) > 0
    overlaps = {(s, v, a, b): sum(min(x, y) for x, y in
                                  zip(two[s, a, b], two[v, 0, 0]))
                for s, v, a, b in product(STATES, STATES, ACTIONS, ACTIONS)}
    assert min(overlaps.values()) == overlaps[D, A, 1, 1] == HALF
    return rows


def check_joint(n):
    b = n // 2
    p = Q(1, 2**n)
    delta = p / 32
    rows = check_arm(n, delta)

    # Integer weights with a common denominator keep the full products exact.
    d = 2 * delta.denominator
    denom = d**n
    support = {}
    for sa, row in rows.items():
        support[sa] = [(t, int(d * q)) for t, q in enumerate(row) if q]
        assert sum(w for _, w in support[sa]) == d

    states = list(product(STATES, repeat=n))
    actions = [a for a in product(ACTIONS, repeat=n) if sum(a) <= b]
    assert len(actions) == sum(comb(n, i) for i in range(b + 1))
    mask = {s: sum(1 << i for i, x in enumerate(s) if x != D) for s in states}
    m = {s: n - s.count(D) for s in states}
    excess = {s: max(m[s] - b, 0) for s in states}
    delay = {s: excess[s] if A in s else 0 for s in states}
    potential = {s: excess[s] + 2**n * delay[s] for s in states}
    assert 1 + (1 - p)/p == 1/p
    assert HALF + delta * (1 + 1/p) <= Q(9, 16)
    assert HALF + delta/p == Q(17, 32)
    # Conditional on j live arms after one step, the next demand has law
    # Bin(j, 1/2). Enumerate its excess over budget and check each increment.
    loss = [Q(sum(comb(j, i)*(i-b) for i in range(b+1, j+1)), 2**j)
            for j in range(n+1)]
    for j in range(b, n):
        assert loss[j+1] - loss[j] == Q(sum(comb(j, i) for i in range(b, j+1)),
                                         2**(j+1)) >= HALF**(b+1)
    assert HALF + delta * 2**(b+1) == HALF + Q(1, 16 * 2**b)

    kernel = {s: [] for s in states}
    transitions = 0
    for s, a in product(states, actions):
        # Equation (1), with all zero-probability outcomes omitted.
        joint = {}
        labels = {}
        recovery = 0
        for outcome in product(*(support[sa] for sa in zip(s, a))):
            y, weights = zip(*outcome)
            w = prod(weights)
            joint[y] = w
            r = (mask[y] & ~mask[s]).bit_count()
            assert excess[y] <= delay[s] + r
            assert m[y] <= m[s] - max(0, s.count(B) - b) + r
            recovery += w*r
            group = labels.setdefault(mask[y], [])
            group.append(w)
        assert sum(joint.values()) == denom
        transitions += len(joint)
        kernel[s].append(joint)

        # Every labeling of a fixed live set occurs with equal probability.
        for live_set, weights in labels.items():
            assert len(weights) == 2**live_set.bit_count()
            assert min(weights) == max(weights)
        assert Q(recovery, denom) == delta * sum(
            x == D and u == 0 for x, u in zip(s, a)) <= n*delta
        assert Q(sum(w for y, w in joint.items() if A not in y), denom) >= p

        def expected(f):
            return Q(sum(w*f[y] for y, w in joint.items()), denom)

        el, eh, ew = map(expected, (excess, delay, potential))
        assert el <= delay[s] + n*delta
        assert eh <= (1-p)*delay[s] + n*delta
        assert ew == el + eh/p
        assert m[s] + ew <= b + potential[s] + n*delta*(1 + 1/p)
        assert ew <= el/p
        assert m[s] + ew <= b + potential[s] + n*delta/p

    # Backward induction with terminal value W tests cancellation over time.
    # Values here are multiplied by denom**t. The maximum runs over all
    # feasible actions at each state, including at every intermediate time.
    values = potential
    scale = 1
    for t in range(1, 6):
        scale *= denom
        values = {s: m[s]*scale + max(sum(w * values[y] for y, w in law.items())
                                      for law in kernel[s])
                  for s in states}
        for s in states:
            assert Q(values[s], scale) - potential[s] <= t*n*Q(17, 32)
    print(f"N={n}: {len(states)*len(actions)} state-action pairs, "
          f"{transitions} positive transitions, horizons 1..5 passed")
    return transitions


def check_penalties():
    # Check the displayed bounds independently of the small populations.
    eps, alpha, k, rho, mu = Q(1, 8), HALF, 2, HALF, 0
    ratio = k/rho
    B = mu + (1 + ratio)*ratio + mu
    factor = (1 + ratio)*ratio + mu + 1
    assert B == 20 and B/eps == 160 and factor == 21
    horizons = list(range(1, 65)) + [159, 160, 161, 319, 320, 321, 10**6]
    for tau in horizons:
        M = 63*tau + 20161
        n = 2*M**2
        # pi < 4, hence sqrt(pi/2) < 3/2. No floating point is needed.
        assert M > 4*(Q(tau, 2) + 160)*21*Q(3, 2)
        rounding = (1 + 2*mu + (1 + ratio)*ratio)*(alpha*n - int(alpha*n))/n
        assert rounding == 0
        for multiplier in (Q(tau, 2), B/eps):  # (15), (21)
            penalty_squared_upper = (multiplier * factor)**2 * Q(4, n)
            assert penalty_squared_upper < Q(1, 4)**2
            assert 1 - eps - Q(1, 4) - rounding == Q(5, 8) > Q(9, 16)
    print(f"Both penalty bounds passed for {len(horizons)} choices of tau")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks are enabled.")
    total = sum(check_joint(n) for n in (2, 4, 6))
    print(f"{total} positive transitions passed in total")
    check_penalties()
