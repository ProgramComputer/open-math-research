"""Independent exact reconstruction of the seven-channel example (Python 3.8+).

Run with ordinary Python assertions enabled. The only input is certificate.txt,
read after solving the system independently in a basis of products of signs.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path

K = 7
p = q = Q(999, 1000)
mu = Q(3, 4)
rho = 1 - p - q
assert -1 < rho < 0 and p == q
labels = tuple(range(K))
bits = list(product((0, 1), repeat=K))
subsets = [frozenset(i for i in labels if x[i]) for x in bits]
empty = frozenset()
first = frozenset([0])


def update(b, active, success):
    """Use channel labels throughout, with the updates on p. 6, (1) and (2)."""
    u = [v * (1 - p) + (1 - v) * q for v in b]
    v = b[active]
    u[active] = (1 - p if success else
                 ((1 - mu) * v * (1 - p) + (1 - v) * q) / (1 - v * mu))
    return tuple(u)


def ranking(b, active=None):
    rest = sorted((i for i in labels if i != active), key=b.__getitem__, reverse=True)
    return tuple(rest) if active is None else (active, *rest)


def ordered(b, order):
    return tuple(b[i] for i in order)


def history():
    """Serve every label once successfully, then apply LBS to a specified word."""
    b = (Q(1, 2),) * K
    for i in labels:
        assert mu * b[i] > 0
        b = update(b, i, True)
    # Use the resulting decision epoch as the comparison's common start.
    b = ordered(b, ranking(b))
    assert len(set(b)) == K
    permutations = [ranking(update(b, 0, False), 0), ranking(update(b, 0, True))]
    assert permutations == [(0, 6, 5, 4, 3, 2, 1), (6, 5, 4, 3, 2, 1, 0)]
    probability = Q(1)
    active = None
    epochs = []
    for outcome in 'FS' * K + 'S':
        if active is None:
            active = ranking(b)[0]
        r = mu * b[active]
        probability *= r if outcome == 'S' else 1 - r
        b = update(b, active, outcome == 'S')
        if outcome == 'S':
            epochs.append(ordered(b, ranking(b)))
            active = None
    beta = tuple((1 + rho ** i) / 2 for i in (2, 4, 6, 8, 10, 12, 1))
    assert epochs[-1] == beta and beta not in epochs[:-1]
    assert len(set(beta)) == K and probability >= (1 - mu)**7 * (mu * (1 - p))**8
    alt = ordered(b, ranking(b, ranking(b)[1]))
    assert alt == (beta[1], beta[0], *beta[2:])
    return permutations, beta, alt


def solve(permutations):
    """Solve g + H - P H = r in products of centered hidden bits.

    With z_i = 2 x_i - 1, E[z'_i | z] = rho z_i before the reordering.
    Multiplying a product indexed by A by z_0 toggles membership of 0.
    The empty column represents g, as any additive constant in H cancels.
    """
    rows = {a: {a: Q(1)} for a in subsets}
    rhs = {a: mu / 2 if a in (empty, first) else Q(0) for a in subsets}
    for col in subsets[1:]:
        decay = rho ** len(col)
        for outcome, perm in enumerate(permutations):
            old = frozenset(perm[i] for i in col)
            # Success has probability mu (1 + z_0) / 2. Failure is its complement.
            base, linear = ((mu/2, mu/2) if outcome else (1-mu/2, -mu/2))
            for row, w in [(old, base), (old ^ first, linear)]:
                rows[row][col] = rows[row].get(col, 0) - decay * w
    # Eliminate the sparsest available row and then back-substitute.
    stack = []
    while rows:
        pivot = min(rows, key=lambda a: len(rows[a]))
        equation = rows.pop(pivot)
        value = rhs.pop(pivot)
        col = pivot
        assert equation[col]
        stack.append((col, equation, value))
        for a, row in rows.items():
            if col not in row:
                continue
            factor = row[col] / equation[col]
            rhs[a] -= factor * value
            for j, w in equation.items():
                new = row.get(j, 0) - factor * w
                if new:
                    row[j] = new
                else:
                    row.pop(j, None)
    sol = {}
    for col, equation, value in reversed(stack):
        lead = equation.pop(col)
        sol[col] = (value - sum(w * sol[j] for j, w in equation.items())) / lead
    g = sol.pop(empty)

    def mean_price(b):
        return sum(w * prod(2 * b[i] - 1 for i in a) for a, w in sol.items())

    return g, mean_price


def check_file(g, mean_price, perm, beta, alt):
    c, G, *h = map(int, Path(__file__).with_name('certificate.txt').read_text().split())
    assert c > 0 and len(h) == len(bits) and g == Q(G, c)
    offset = mean_price(bits[0])
    for x, v in zip(bits, h):
        assert 0 <= v < 40 * c and Q(v, c) == mean_price(x) - offset

    # Also check every equation in the original coordinates. Enumerate actual
    # next channel states by label before assigning their next rank.
    prices = dict(zip(bits, h))
    for x in bits:
        mass = value = 0
        for y in bits:
            weight = prod(999 if a != b else 1 for a, b in zip(x, y))
            mass += weight
            for outcome, count in enumerate((4 - 3*x[0], 3*x[0])):
                value += weight * count * prices[ordered(y, perm[outcome])]
        assert mass == 1000**K
        assert 4 * mass * (G + prices[x]) == 3 * x[0] * mass * c + value

    def direct(b):
        return sum(v * prod(t if bit else 1 - t for t, bit in zip(b, x))
                   for x, v in prices.items()) / c

    for b in (beta, alt):
        assert direct(b) == mean_price(b) - offset


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    permutations, beta, alt = history()
    g, mean_price = solve(permutations)
    gain = mean_price(alt) - mean_price(beta)
    assert Q('0.59482255') < g < Q('0.59482256')
    assert Q(1, 15000) < gain < Q(1, 14000)
    check_file(g, mean_price, permutations, beta, alt)
    print('PASS. Independent solution and all 128 hidden-state rows agree.')
    print(f'LBS rate {float(g):.13g}, relative value gain {float(gain):.13g} (rounded).')


if __name__ == '__main__':
    main()
