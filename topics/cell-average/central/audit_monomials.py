"""Independent verification in the monomial basis using directed Decimal rounding.

The supplied bracket is only a guess. Check both endpoints by testing the
matrix pencil of the area and boundary averages, then solve for its kernel
without the Legendre formulas. Work throughout with lambda times L.
"""
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction

from quotient import bracket, SCALE

down = Context(prec=200, rounding=ROUND_FLOOR)
up = Context(prec=200, rounding=ROUND_CEILING)


def scalar_check():
    """Reconstruct the corner values and leading coefficients by recurrence."""
    d = {-1: 0, -2: 0}
    leading = {0: Fraction(1)}
    for k in range(201):
        d[k] = d[k-2] + 2*k + 1
        if k:
            leading[k] = leading[k-1] * Fraction(2*k-1, k)
    bounds = []
    for m in range(1, 100):
        n = 2*m - 1
        for t in range(10, 41):
            z = d[n] + Fraction(t, 10)
            value = {k: d[k] / (z-d[k]) for k in range(-1, n+1)}
            weights = [(value[k]-value[k-2])*value[n-k] for k in range(1, n+1, 2)]
            if sum(weights) < 1:
                break
        else:
            raise AssertionError('No upper bound')
        coeffs = [(k+1)*leading[k+1]*(n-k+1)*leading[n-k+1]/((z-d[k])*(z-d[n-k]))
                  for k in range(1, n+1, 2)]
        bounds.append((sum(coeffs[:-1])/coeffs[-1], m, t))
        assert weights[-1]*(z-1)/z > Fraction(1, 5)
    assert max(bounds)[0] < Fraction(893, 1000)
    print('PASS m=1,...,99, maximum bound at (m,d) =', max(bounds)[1:])


class Box:
    def __init__(self, a, b=None):
        self.a = Decimal(a)
        self.b = self.a if b is None else Decimal(b)
        assert self.a <= self.b

    def __add__(self, v):
        return Box(down.add(self.a, v.a), up.add(self.b, v.b))

    def __sub__(self, v):
        return Box(down.subtract(self.a, v.b), up.subtract(self.b, v.a))

    def __mul__(self, v):
        pairs = [(a, b) for a in (self.a, self.b) for b in (v.a, v.b)]
        return Box(min(down.multiply(*p) for p in pairs),
                   max(up.multiply(*p) for p in pairs))

    def __truediv__(self, v):
        assert v.a > 0
        return Box(down.divide(self.a, v.b if self.a >= 0 else v.a),
                   up.divide(self.b, v.a if self.b >= 0 else v.b))


def residual(z, a, b):
    assert a % 2 == b % 2 == 0
    return (z - Box(a+b+2)) / Box((a+1)*(b+1))


def gram(points, measure):
    return [[measure(a+c, b+d) for a, b in points] for c, d in points]


def pivots(matrix, negative_last=False):
    """Symmetric elimination, storing the updated lower triangle only."""
    for k, row in enumerate(matrix):
        if negative_last and k == len(matrix)-1:
            assert row[k].b < 0
        else:
            assert row[k].a > 0
        for i in range(k+1, len(matrix)):
            ratio = matrix[i][k] / row[k]
            for j in range(k+1, i+1):
                matrix[i][j] = matrix[i][j] - ratio*matrix[j][k]


def solve(rows):
    """Gauss-Jordan reduction of an augmented matrix."""
    n = len(rows)
    for k in range(n):
        pivot = rows[k][k]
        for j in range(k+1, n+1):
            rows[k][j] = rows[k][j] / pivot
        for i in range(n):
            if i != k:
                for j in range(k+1, n+1):
                    rows[i][j] = rows[i][j] - rows[i][k] * rows[k][j]
    return [r[-1] for r in rows]


def verify(n):
    proposal = bracket((n+1)//2)
    z = Box(proposal.lo, proposal.hi) / Box(SCALE)
    terms = [(a, b) for a in range(1, n+1, 2) for b in range(0, n-a+1, 2)]
    assert terms[-1] == (n, 0)
    # Inertia changes from one negative eigenvalue to zero. The leading
    # principal submatrix omitting the pure power stays positive definite.
    for endpoint, negative in [(z.a, True), (z.b, False)]:
        pivots(gram(terms, lambda a, b: residual(Box(endpoint), a, b)), negative)
    pencil = gram(terms, lambda a, b: residual(z, a, b))
    rows = [r[:-1] + [Box(0)-r[-1]] for r in pencil[:-1]]
    q = dict(zip(terms, solve(rows) + [Box(1)], strict=True))
    tail = Box(0)
    for point, value in q.items():
        if point != (n, 0) and sum(point) == n:
            tail += Box(max(value.a.copy_abs(), value.b.copy_abs()))
    assert tail.b < 1
    # Use only the rectangular basis for the prescribed moments. Recover
    # every other even moment, choosing the y relation whenever possible.
    values = {(a, b): residual(z, a, b)
              for a in range(0, n, 2) for b in range(0, n, 2)}
    for h in range(n+1, 4*n-3, 2):
        missing = [(a, h-a) for a in range(h, -1, -2) if (a, h-a) not in values]
        rows = []
        for a, b in missing:
            rhs, coefficients = Box(0), {}
            for (u, v), weight in q.items():
                xy = (a+v, b-n+u) if b >= n else (a-n+u, b+v)
                if xy in values:
                    rhs -= weight * values[xy]
                else:
                    assert xy in missing and xy not in coefficients
                    coefficients[xy] = weight
            rows.append([coefficients.get(ix, Box(0)) for ix in missing] + [rhs])
        values.update(zip(missing, solve(rows), strict=True))
    count = 0
    for parity in range(4):
        basis = [(a, b) for b in reversed(range(n)) for a in reversed(range(n))
                 if 2*(a % 2)+(b % 2) == parity]
        pivots(gram(basis, lambda a, b: values[a, b]))
        count += len(basis)
    assert count == n*n
    print(f'PASS n={n}, {count} positive pivots (monomial audit)')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    scalar_check()
    for n in range(5, 16, 2):
        verify(n)
