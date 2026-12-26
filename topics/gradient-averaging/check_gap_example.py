"""Exact arithmetic for gap-example.md. Run with Python 3 using only the standard library."""
from fractions import Fraction as F


def require(condition):
    if not condition:
        raise AssertionError("certificate mismatch")


def basis(size):
    return [tuple(F(i == j) for j in range(size)) for i in range(size)]


def minus(x, y, factor=1):
    return tuple(a - factor * b for a, b in zip(x, y))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def determinant(a):
    if not a:
        return 1
    return sum((-1) ** j * v * determinant([r[:j] + r[j+1:] for r in a[1:]])
               for j, v in enumerate(a[0]))


def positive(a, expected):
    require(all(x == y for r, s in zip(a, zip(*a)) for x, y in zip(r, s)))
    minors = [determinant([r[:i] for r in a[:i]]) for i in range(1, len(a) + 1)]
    require(minors == expected and min(minors) > 0)


steps = [F(9, 5), F(19, 10), F(6, 5)]
benchmark = F(1, 2 + 4 * sum(steps))
upper = F(7, 125)
lower = F(119, 2000)
restricted = F(951, 20000)


def sites(x0, gradients):
    x = [x0]
    for step, g in zip(steps, gradients):
        x.append(minus(x[-1], g, step))
    y = [minus(a, b) for a, b in zip(x, gradients)]
    return x, y


def scalar():
    require(benchmark == F(5, 108))
    p = 2 * benchmark
    final = 1 - sum(steps) * p
    require(final > p and p * final - p * p / 2 == benchmark)
    a, b, c = steps
    g1 = 1 / (1 + a)
    last = (b - 1) * (a - 1) / (1 + (b - 1) * a)
    bounds = [(c - 1)**2 / 2, (a - 1)**2 / (2 + 4 * (b + c)),
              ((b - 1) * g1)**2 / (2 + 4 * c), last**2 / 2]
    require(g1 == F(5, 14) and last == F(36, 131))
    require(max(bounds) < benchmark)


def check_run(x0, g0, g1, k, product, scale, rows, gap):
    gradients = [g0, g1, k, k]
    x, y = sites(x0, gradients)
    require(product(x0, x0) == 1)
    for i, (u, row) in enumerate(zip(y, rows)):
        values = [scale * product(u, v) for v in (g0, g1, k)]
        require(values == row)
        require(values[min(i, 2)] == max([0] + values))
    require(product(k, y[3]) + product(k, k) / 2 == gap)
    return x


def examples():
    x0 = (F(1), F(0))
    g1 = (-F(1, 2), F(7, 20))
    k = (F(1, 10), -F(3, 20))
    x = check_run(x0, x0, g1, k, dot, 4000, [
        [0, 0, 0], [-1200, 110, 90], [200, -821, 329], [-280, -329, 173]], lower)
    require(x[1:] == [(-F(4, 5), 0), (F(3, 20), -F(133, 200)),
                      (F(3, 100), -F(97, 200))])
    gram = [[10000, 3122, -373, 832], [3122, 2440, -1049, 157],
            [-373, -1049, 877, -81], [832, 157, -81, 134]]
    positive(gram, [10000, 14653116, 3950431560, 32438800929])

    def product(u, v):
        return dot(u, [dot(row, v) for row in gram]) / 10000

    x0, g0, g1, k = basis(4)
    x = check_run(x0, g0, g1, k, product, 100000, [
        [6820, 6760, 6750], [-2210, 6382, 6304],
        [5661, -701, 5693], [3777, 271, 4085]], restricted)
    margins = [100000 * product(k, minus(w, x[3])) for w in x[:3]]
    require(margins == [2895, 69, 1608] and min(margins) > 0)


def certificate():
    weights = [[0, 20, 14, 20], [0, 0, 9, 72], [3, 0, 0, 127],
               [0, 0, 61, 0], [51, 61, 46, 92]]
    require(min(map(min, weights)) >= 0)
    expected = [[1120, -2040, -2440, -1840, -3680],
                [-2040, 3888, 4804, 3640, 7264],
                [-2440, 4804, 6119, 4656, 9204],
                [-1840, 3640, 4656, 4400, 6208],
                [-3680, 7264, 9204, 6208, 14880]]
    e = basis(5)
    x0, g0, g1, g2, k = e
    zero = (F(0),) * 5
    gradients = [g0, g1, g2, k, zero]
    x, _ = sites(x0, gradients)
    x.append(zero)
    d = minus(x[1], x[3])
    require(d == (0, 0, steps[1], steps[2], 0))
    matrix = [[F(0) for _ in e] for _ in e]
    values = [0, 0, 0, -1, 0]

    def add(coefficient, u, v):
        for r in range(5):
            for s in range(5):
                matrix[r][s] += coefficient * (u[r] * v[s] + u[s] * v[r]) / 2

    add(upper, x0, x0)
    add(-F(1, 10), k, d)
    add(-F(1, 200), d, d)
    # Expand -lambda_ij I_ij directly in the original x,g,f variables.
    for i, row in enumerate(weights):
        for j, numerator in enumerate(row):
            weight = F(numerator, 250)
            values[i] -= weight
            values[j] += weight
            add(weight, gradients[j], minus(x[i], x[j]))
            difference = minus(gradients[i], gradients[j])
            add(weight / 2, difference, difference)
    require(values == [0, 0, 0, 0, -1])
    require([[20000 * v for v in row] for row in matrix] == expected)
    positive(expected, [1120, 192960, 10080320, 8620375040, 1942370140160])


if __name__ == "__main__":
    scalar()
    examples()
    certificate()
    require(benchmark < restricted < upper < lower)
    print("Passed scalar arithmetic, two projection tests, suffix margins and dual matrix.")
    print(benchmark, "<", restricted, "<", upper, "<", lower)
