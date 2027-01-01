#!/usr/bin/env python3
"""Check the planar counterexample to the multivariate extension of (49).

Use Python 3 and only its standard library. All arithmetic is rational.
The finite grids below determine polynomials by degree, so these are exact
identity tests. Source: https://arxiv.org/pdf/2506.22764v1#page=30
"""

from fractions import Fraction as Q
from itertools import product


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


# The coefficient at (i, j) multiplies u**i v**j. Expand the objective
# independently of any proposed expressions for its derivatives.
F = {
    (1, 0): Q(-1, 1000),
    (2, 0): Q(-499, 2000),
    (3, 0): Q(-1, 10),
    (2, 1): Q(2, 5),
    (1, 2): Q(3, 10),
    (0, 3): Q(-2, 15),
}


def derivative(poly, axis):
    result = {}
    for powers, coefficient in poly.items():
        if powers[axis]:
            lower = list(powers)
            lower[axis] -= 1
            result[tuple(lower)] = powers[axis] * coefficient
    return result


def value(poly, u, v):
    return sum((a * u**i * v**j for (i, j), a in poly.items()), Q(0))


def main():
    axes = range(2)
    gradient = [derivative(F, i) for i in axes]
    hessian = [[derivative(g, j) for j in axes] for g in gradient]
    check(hessian[0][1] == hessian[1][0], "Hessian symmetry")
    check(all(i + j <= 1 for row in hessian for p in row for i, j in p),
          "affine Hessian")

    x, y = (0, 0), (1, 0)
    at_x = [[value(p, *x) for p in row] for row in hessian]
    # Affinity gives H(w+z)-H(w) = H(z)-H(0) for arbitrary w.
    # Each entry of A^T A - (u^2+v^2)I has degree at most two
    # in each variable. Three distinct nodes per axis suffice.
    for u, v in product(range(3), repeat=2):
        A = [[value(hessian[i][j], u, v) - at_x[i][j] for j in axes]
             for i in axes]
        for i, j in product(axes, repeat=2):
            gram = sum(A[k][i] * A[k][j] for k in axes)
            check(gram == (u**2 + v**2 if i == j else 0), "Hessian increment")

    # (CNM) at x = 0 and M = 1, temporarily treating r as independent.
    def model(u, v, r):
        z = (u, v)
        linear = sum(value(gradient[i], *x) * z[i] for i in axes)
        quadratic = sum(z[i] * at_x[i][j] * z[j]
                        for i, j in product(axes, repeat=2))
        return value(F, *x) + linear + quadratic / 2 + Q(r**3, 6)

    minimum = model(*y, 1)
    # After subtracting the certificate the remaining polynomial must
    # equal (r^2-u^2-v^2)/4. Degrees in u,v,r are at most 2,2,3.
    # Fixing all but one variable and using the univariate root bound
    # successively on each axis proves the identity on all of R^3.
    for u, v, r in product(range(3), range(3), range(4)):
        certificate = (Q((u - 1)**2, 2000) + Q(v**2, 4)
                       + Q((r - 1)**2 * (2*r + 1), 12))
        check(model(u, v, r) - minimum - certificate == Q(r**2 - u**2 - v**2, 4),
              "model identity")
    # For the actual radius, r^2 = u^2+v^2 and r >= 0. Every term of
    # the certificate is nonnegative. The first two force (u,v) = y
    # at equality, and all three vanish there.

    decrease = value(F, *x) - value(F, *y)
    g = tuple(value(p, *y) for p in gradient)
    norm_sq = sum(t**2 for t in g)
    check(decrease == Q(701, 2000) and g == (Q(-4, 5), Q(2, 5)),
          "endpoint values")
    check(decrease > 0 and norm_sq > 0, "signs before taking fourth powers")
    margin = Q(5, 12)**4 * norm_sq**3 - decrease**4
    check(margin > 0, "strict violation")
    print("PASS: global Hessian bound and unique global model minimum")
    print(f"decrease = {decrease}, squared gradient norm = {norm_sq}")
    print(f"fourth-power margin = {margin}")


if __name__ == "__main__":
    main()
