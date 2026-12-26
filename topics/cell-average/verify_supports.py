"""Check the exceptional support inequalities in structural.md."""
from fractions import Fraction as F

# n, i, j, p, q. Exchange i with j and p with q for the other half.
tests = [
    (3, 1, 1, F(1, 3), F(1, 3)),
    (4, 1, 1, F(5, 12), F(5, 12)),
    (4, 2, 1, F(8, 15), F(2, 5)),
    (5, 1, 1, F(5, 11), F(5, 11)),
    (5, 2, 1, F(7, 12), F(4, 9)),
    (5, 2, 2, F(4, 7), F(4, 7)),
    (5, 3, 1, F(7, 11), F(7, 16)),
]
expected = {(n, i, j) for n in range(2, 6) for i in range(n)
            for j in range(1, i + 1) if i + j < n}
if expected != {(n, i, j) for n, i, j, p, q in tests}:
    raise ValueError("exceptional index set incomplete")


def moment(n, i, j):
    c = (n + 1) * (n + 2) // 2
    return F(c - 1 - 2 * (i + j), (2 * i + 1) * (2 * j + 1))


checks = 0
for n, i, j, p, q in tests:
    if not (0 < p <= 1 and 0 < q <= 1):
        raise ValueError("point outside box")
    ratios = []
    for r in range(n + 1):
        for s in range(n + 1 - r):
            lhs = moment(n, r, s)
            rhs = moment(n, i, j) * p ** (r - i) * q ** (s - j)
            if lhs < rhs or ((r, s) == (i, j) and lhs != rhs):
                raise ValueError((n, i, j, r, s, lhs, rhs))
            if (r, s) != (i, j):
                ratios.append(lhs / rhs)
            checks += 1
    print((n, i, j), p, q, "smallest ratio away from contact", min(ratios))
print("PASS", len(tests), "supports and", checks, "inequalities")
