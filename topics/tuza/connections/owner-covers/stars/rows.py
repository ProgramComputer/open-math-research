"""Check local losses in half units, per unprotected label.

A type (a,b) has its own matching color a. With two designations on
its owner, b is the color of its other position. With three, b is None.
"""
from itertools import combinations_with_replacement
from math import comb

COLORS = tuple(range(3))
TYPES = [(a, b) for a in COLORS for b in (*COLORS, None) if b != a]


def loss(row):
    total = 0
    for c in COLORS:
        t = sum(a == c for a, b in row)
        f = sum(b == c for a, b in row)
        j = sum(b is None and a != c for a, b in row)
        e = len(row) - t - f - j
        assert e >= 0
        loss_left = 2 - j - 2*f - e
        loss_right = j + 2*f - 4
        total += min(2, max(0, loss_left, loss_right)) - e - 2*(not t)
    return total


def main():
    for h in range(1, 7):
        rows = list(combinations_with_replacement(TYPES, h))
        assert len(rows) == comb(8+h, h)
        bad = [row for row in rows if loss(row) > 0]
        worst = max(map(loss, rows))
        if h <= 5:
            assert not bad
        print(h, len(rows), len(bad), worst)


if __name__ == '__main__':
    main()
