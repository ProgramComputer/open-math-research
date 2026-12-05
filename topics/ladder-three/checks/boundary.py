"""Exact arithmetic for the cap-three ladder bounds from the OGF in issue #2646.

Run with Python 3. Requires only the standard library.
"""

from itertools import zip_longest
from math import comb


def add(a, b):
    result = [x + y for x, y in zip_longest(a, b, fillvalue=0)]
    while result and result[-1] == 0:
        result.pop()
    return result


def mul(a, b):
    result = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    while result and result[-1] == 0:
        result.pop()
    return result


def evaluate(poly, t):
    value = 0
    for coefficient in reversed(poly):
        value = coefficient + t * value
    return value


# Coefficient lists in t, transcribed from the numerator and lag table
# at https://github.com/PerAlexandersson/RealRooted/issues/2646.
numerator = [[1], [0, -1], [0, -4], [0, -1, -1], [], [0, 0, 0, 1], [0, 0, 0, 1]]
lag = [
    [1, 2],
    [0, 13],
    [0, 7, 4, -1],
    [0, 1, -1, -4],
    [0, 0, -2, -11, -1],
    [0, 0, 0, -9, -2],
    [0, 0, 0, -2, 4, -1],
    [0, 0, 0, 0, 2],
    [],
    [0, 0, 0, 0, 0, 1],
]

rows = []
for width in range(12):
    row = numerator[width] if width < len(numerator) else []
    for j, coefficient in enumerate(lag, 1):
        if j <= width:
            row = add(row, mul(coefficient, rows[width - j]))
    rows.append(row)

# Beyond the initial rows the constant coefficient is inherited at lag one.
# For the top degree, only lags one and three contribute. Their multipliers
# give 2 a[n-1] - a[n-3], hence positive nondecreasing top coefficients.
assert [coefficient[0] if coefficient else 0 for coefficient in lag] == [1] + [0] * 9
assert all(len(coefficient) <= j + 1 for j, coefficient in enumerate(lag, 1))
assert {
    j: coefficient[-1]
    for j, coefficient in enumerate(lag, 1)
    if len(coefficient) == j + 1
} == {1: 2, 3: -1}
assert all(len(row) == width + 1 and row[0] == 1 for width, row in enumerate(rows))
leading = [row[-1] for row in rows]
assert all(0 < a <= b for a, b in zip(leading, leading[1:]))

bounds = [2, 9, 30, 30, 65, 65] + [140] * 6
signed_boundary = [(-1) ** i * evaluate(row, -bounds[i]) for i, row in enumerate(rows)]
assert all(value > 0 for value in signed_boundary)
print("Moving boundary evaluations:", signed_boundary)

# U_j = (-1)^j L_j(-140). Synthetic division of the recurrence polynomial
# by (x-168) yields the recurrence for U_{j+1}-168 U_j.
signed_lag = [(-1) ** j * evaluate(c, -140) for j, c in enumerate(lag, 1)]
root = 168
quotient = [signed_lag[0] - root]
for coefficient in signed_lag[1:]:
    quotient.append(root * quotient[-1] + coefficient)
assert all(value > 0 for value in quotient)
initial = [(-1) ** i * evaluate(row, -140) for i, row in enumerate(rows)]
assert all(value > 0 for value in initial)
assert all(b - root * a > 0 for a, b in zip(initial[1:], initial[2:]))
print("Stable signed recurrence:", signed_lag)
print("Synthetic division coefficients:", quotient)
print("Stable signed base values:", initial)

# Prove the finite adjacent determinant inequalities for i=1 through 8.
# For D_i(x) = x^v Q(x) and x=B*u/(1+u), the coefficient positivity of
# (1+u)^deg(Q) Q(B*u/(1+u)) proves strict positivity inside the interval.
# Its top coefficient is Q(B), giving the right endpoint too.
minimum = []
for i in range(1, 9):
    left = mul(rows[i], rows[i])
    right = [-a for a in mul(rows[i - 1], rows[i + 1])]
    determinant = [(-1) ** j * a for j, a in enumerate(add(left, right))]
    first = next(j for j, a in enumerate(determinant) if a)
    q = determinant[first:]
    degree = len(q) - 1
    bound = bounds[i]
    transformed = [
        sum(q[k] * bound**k * comb(degree - k, j - k) for k in range(j + 1))
        for j in range(degree + 1)
    ]
    assert all(a > 0 for a in transformed)
    minimum.append(min(transformed))
print("Minimum numerator coefficients for finite determinants:", minimum)
