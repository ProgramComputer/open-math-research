"""Independent check of real orders for the three-period inventory instance.

Run python3 check_affine.py to solve the continuous Bellman equations exactly.
Pass the path to paper.tex to compare every entry with the manuscript tables.
Only the Python 3.9+ standard library is needed. Keep assertions enabled.
"""

import re
import sys
from bisect import bisect_right
from fractions import Fraction as R
from itertools import combinations
from pathlib import Path


class AffinePieces:
    """Continuous piecewise affine function specified by exact knot values."""

    def __init__(self, points):
        self.knots = []
        for x, v in sorted(points):
            assert isinstance(x, R) and isinstance(v, R)
            assert not self.knots or self.knots[-1][0] < x
            while len(self.knots) >= 2:
                (a, u), (b, w) = self.knots[-2:]
                if (v - w) * (b - a) != (w - u) * (x - b):
                    break
                self.knots.pop()  # Adjacent segments have the same slope.
            self.knots.append((x, v))
        self.xs = [x for x, v in self.knots]

    def __call__(self, x):
        assert self.xs[0] <= x <= self.xs[-1]
        j = min(len(self.xs) - 1, bisect_right(self.xs, x))
        (a, u), (b, v) = self.knots[j - 1:j + 1]
        return u + (v - u) * (x - a) / (b - a)


def transformed(f, left, right):
    """Compute G on [left,right+3] from the preceding value function."""
    # The current charge has one kink at zero. Demand shifts that kink
    # and each knot of the preceding value function by either 2 or 9.
    demand = [(2, R(24, 25)), (9, R(1, 25))]
    points = {left, right + 3}
    for d, probability in demand:
        points.update(t + d for t in [R(0), *f.xs] if left < t + d < right + 3)

    def value(y):
        return y + sum(prob * (max(2 * (y-d), -17 * (y-d)) + f(y-d))
                       for d, prob in demand)

    return AffinePieces((y, value(y)) for y in points)


def minimize(g, left, right):
    """Take the lower envelope of all relevant real-order costs."""
    cuts = {left, right}
    for t in g.xs:
        cuts.update(x for x in (t, t-3) if left < x < right)
    cuts = sorted(cuts)
    values = {}
    for a, b in zip(cuts, cuts[1:]):
        # For a < x < b, G is affine at x and x+3 and the same knots t
        # lie between them. Store each affine cost at its two endpoints.
        lines = [(g(a)-a, g(b)-b), (5+g(a+3)-a, 5+g(b+3)-b)]
        lines.extend((5+g(t)-a, 5+g(t)-b) for t in g.xs if b <= t <= a+3)
        # A knot exactly at x or x+3 cannot improve the endpoint minimum.
        # The first action has no setup charge at x and the second covers x+3.
        at = {R(0), R(1)}
        for (u, v), (w, z) in combinations(lines, 2):
            if (u - w) * (v - z) < 0:
                at.add((u - w) / ((u - w) - (v - z)))
        # No two lines change their order between adjacent candidates.
        for s in at:
            x = (1-s)*a + s*b
            minimum = min((1-s)*u + s*v for u, v in lines)
            assert values.get(x, minimum) == minimum
            values[x] = minimum
    return AffinePieces(values.items())


def check_root(g, f):
    for i, winner, diff, opt in [(1, 3, -457, 641025), (2, 2, 1, 624775),
                                 (3, 3, -1, 553275)]:
        x = R(i)
        # Include zero at the right-hand limit of the paid branch.
        # A strict minimum at a positive knot is attained and unique.
        knots = {x, x+3} | {t for t in g.xs if x < t < x+3}
        paid = {t-x: 5+g(t)-x for t in knots}
        least = min(paid.values())
        assert [q for q in paid if paid[q] == least] == [winner]
        gap = least - (g(x)-x)
        assert gap == R(diff, 25)
        assert f(x) == min(least, g(x)-x) == R(opt, 15625)
        print(f"Stock {i}, best positive order {winner}, cost over waiting {gap}")
    assert 5 + g(R(5)) - g(R(2)) == R(67, 125)
    assert 5 + g(R(6)) - g(R(3)) == R(-1, 25)


def check_tables(path, results):
    """The comparison uses the manuscript only after computing the answer."""
    text = path.read_text(encoding="utf-8")
    text = text.replace(r'\textbf{', '').replace('}', '').replace('$', '')
    pattern = r'^\s*(-?\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)'
    rows = [tuple(map(int, m.groups())) for m in re.finditer(pattern, text, re.M)]
    assert len(rows) == 15, "Expected the two action tables in their original layout."
    for n, states, table in [(2, [*range(-8, -2), *range(-1, 5)], rows[:12]),
                             (3, [1, 2, 3], rows[12:])]:
        g, f = results[n]
        assert [row[0] for row in table] == states
        for i, *targets in table:
            x = R(i)
            actual = [(5*(q > 0) + g(x+q)-x) * 25**n for q in range(4)]
            assert actual == targets, (n, i, actual, targets)
            assert f(x) * 25**n == min(targets)
    print("All 60 scaled action costs and 15 row minima agree with the manuscript.")


def main():
    if not __debug__ or len(sys.argv) > 2:
        raise SystemExit("Run python3 check_affine.py [path/to/paper.tex] without -O.")
    # From [1,3], a single transition expands [a,b] to [a-9,b+1].
    f = AffinePieces([(R(-26), R(0)), (R(6), R(0))])
    results = {}
    for n, (a, b) in enumerate([(-17, 5), (-8, 4), (1, 3)], 1):
        g = transformed(f, R(a), R(b))
        f = minimize(g, R(a), R(b))
        results[n] = g, f
        print(f"{n} periods, {len(g.xs)} knots for G and {len(f.xs)} for f")
        if n == 1:
            for x in range(a, b+1):
                target = -106-425*x if x <= -1 else 294-25*x if x < 2 else 31*x+57
                assert 25 * f(R(x)) == target
    check_root(g, f)
    if len(sys.argv) == 2:
        check_tables(Path(sys.argv[1]), results)
    print("All real-order checks passed.")


if __name__ == "__main__":
    main()
