"""Check the finite coefficient inequalities for the width-three interpolation proof."""

from itertools import combinations

import sympy as s
from sympy import QQ
from sympy.polys.rings import ring


u, z, w = s.symbols("u z w")

# Index i + 2 stores F_i, including F_{-2} and F_{-1}.
path_polynomials = [0, 0, 1, 1, 1 - u, 1 - 4*u + u*u]
for n in range(4, 8):
    path_polynomials.append(s.expand(
        path_polynomials[n + 1] - u*path_polynomials[n]
        + (u*u - 2*u)*path_polynomials[n - 1] + u*u*path_polynomials[n - 2]
    ))

characteristic = [1, -u, 2*u*(u - 1), -u*u*(u*u - 2*u + 3),
                  -2*u**3*(u - 1), -u**5, -u**6]
column_pairs = list(combinations(range(4), 2))


def terminal_row(m):
    f = path_polynomials
    return [f[m + 2], f[m + 1], f[m] - u*f[m - 1], f[m]]


def minor(m, i, j):
    full, deleted = terminal_row(m), terminal_row(m - 1)
    return s.expand(full[i]*deleted[j] - full[j]*deleted[i])


def minor_numerator(i, j):
    return s.factor(sum(
        (z/u)**(m - 2) * sum(
            characteristic[k] * minor(m - k, i, j) for k in range(m - 1)
        )
        for m in range(2, 8)
    ))


numerators = [minor_numerator(i, j) for i, j in column_pairs]
expected_numerators = [
    -u + (u - 2)*z - (u*u - 2*u + 3)*z**2 + (2 - 2*u)*z**3 - u*z**4 - u*z**5,
    -1 - z + (2 - 2*u)*z**2 - u*z**3 - u*z**4,
    -1 + (u - 2)*z,
    -1 + z + (1 - u)*z**2,
    -1 - z**2,
    -z - z**3,
]
assert all(s.expand(actual - expected) == 0
           for actual, expected in zip(numerators, expected_numerators))

articulation = s.Matrix([[0, 1], [1, -1]])
edge_insertion = s.Matrix([[0, -u], [-u, u*u]])
middle = s.diag(articulation, edge_insertion)
cross_pairs = range(1, 5)
mixed = sum(
    middle.extract(column_pairs[i], column_pairs[j]).det()
    * numerators[i] * numerators[j].subs(z, w)
    for i in cross_pairs for j in cross_pairs
)
bernstein_numerator = 2*numerators[0]*numerators[0].subs(z, w) - mixed

coefficient_field = QQ.frac_field(u)
U, = coefficient_field.gens
series_ring, z, w = ring("z,w", coefficient_field)
H = series_ring.from_expr(bernstein_numerator)
A = U - 2 + 3/U
c = 2 - 2/U
d = c - 1
q1 = (2*c*c - 2*c - 2)/A
q2 = (A*c*d - 2*c - 2)/(A - c*c)
x = s.Symbol("x")


def transform(value, lo, hi):
    polynomial = s.Poly.from_dict(dict(value.items()), x, domain=QQ)
    if hi is None:
        return polynomial.shift(lo)
    numerator = s.Poly(hi*x + lo, x, domain=QQ)
    denominator = s.Poly(x + 1, x, domain=QQ)
    return polynomial.transform(numerator, denominator)


def is_nonnegative(value, lo, hi):
    if not value:
        return True
    numerator = transform(value.numer, lo, hi)
    denominator = transform(value.denom, lo, hi)
    if denominator.LC() < 0:
        numerator, denominator = -numerator, -denominator
    return all(coefficient >= 0
               for polynomial in (numerator, denominator)
               for coefficient in polynomial.all_coeffs())


def check_coefficients(name, polynomial, degree, lo, hi,
                       denominator_scale=0, denominator_step=1):
    assert all(max(index) <= degree for index in polynomial)
    zero = coefficient_field.zero
    assert polynomial == polynomial.compose([(z, w), (w, z)])
    for i in range(degree + 1):
        for j in range(i, degree + 1):
            coefficient = sum(
                denominator_scale**(a + b)
                * polynomial.get((i - denominator_step*a, j - denominator_step*b), zero)
                for a in range(i // denominator_step + 1)
                for b in range(j // denominator_step + 1)
            )
            assert is_nonnegative(coefficient, lo, hi), (name, i, j)
    print(f"{name}: verified", flush=True)


check_coefficients("small", H, 5, 0, 1, denominator_scale=1)
check_coefficients("medium", H*(1 + z + (1 - c)*z*z)*(1 + w + (1 - c)*w*w),
                   7, 1, 2)
large_branches = [
    ("large zero", 2, s.Rational(21, 4), 0, d),
    ("large one", s.Rational(26, 5), s.Rational(127, 20), q1, d),
    ("large two", s.Rational(63, 10), None, q2, A*d + c*q2 - c - 1),
]
for name, lo, hi, q, k in large_branches:
    R_z = 1 + z - d*z*z + q*z**3 + k*z**4
    R_w = 1 + w - d*w*w + q*w**3 + k*w**4
    check_coefficients(name, H*R_z*R_w, 9, lo, hi,
                       denominator_scale=A - 2*c + 1 - q, denominator_step=3)

assert is_nonnegative(2*c - A*d, 2, s.Rational(21, 4))
print("Verified all interpolation coefficients and the initial branch bound.")
