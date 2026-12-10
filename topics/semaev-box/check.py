"""Independent finite checks accompanying the blind determinant review.

Requires only the Python 3 standard library. Polynomial coefficients, the
Sylvester determinant, and the subset ratios are all computed exactly.
"""

from fractions import Fraction
from itertools import permutations, product


def check_subsets(dimension, side, step):
    points = list(product(range(side), repeat=dimension))
    point_bits = {point: 1 << index for index, point in enumerate(points)}
    point_weights = [(point_bits[point], sum(point)) for point in points]
    candidate_boxes = []

    for corner in points:
        # The boxes at a single corner are nested, so the number that fit is
        # the largest fitting depth.
        for depth in range(1, min(corner) // step + 1):
            axes = [range(coordinate - step * depth, coordinate + 1) for coordinate in corner]
            candidate_boxes.append(sum(point_bits[point] for point in product(*axes)))

    capacity = step * dimension * (dimension + 1)
    upper_ratio = Fraction(2, capacity)
    largest = Fraction(0)
    checked = 0
    for subset in range(1, 1 << len(points)):
        weight = sum(weight for bit, weight in point_weights if subset & bit)
        if weight == 0:
            continue
        budget = sum((box & subset) == box for box in candidate_boxes)
        assert capacity * budget <= 2 * weight, (dimension, side, step, subset)
        largest = max(largest, Fraction(budget, weight))
        checked += 1

    print(f"m={dimension} side={side} D={step} subsets={checked} max={largest} upper={upper_ratio}")
    return checked, largest


# Sparse polynomials in four variables, indexed by exponent vectors.
ONE = {(0, 0, 0, 0): 1}
X, Z, W, T = (
    {tuple(int(i == variable) for i in range(4)): 1}
    for variable in range(4)
)


def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for exponents, coefficient in polynomial.items():
            result[exponents] = result.get(exponents, 0) + coefficient
    return {exponents: coefficient for exponents, coefficient in result.items() if coefficient}


def scale(polynomial, scalar):
    return {exponents: scalar * coefficient for exponents, coefficient in polynomial.items() if scalar}


def multiply(left, right):
    result = {}
    for left_exponents, left_coefficient in left.items():
        for right_exponents, right_coefficient in right.items():
            exponents = tuple(a + b for a, b in zip(left_exponents, right_exponents))
            result[exponents] = result.get(exponents, 0) + left_coefficient * right_coefficient
    return {exponents: coefficient for exponents, coefficient in result.items() if coefficient}


def semaev_quadratic(a, b, u, v):
    """Coefficients in descending powers of the eliminated variable."""
    uv = multiply(u, v)
    u_plus_v = add(u, v)
    u_minus_v = add(u, scale(v, -1))
    uv_minus_a = add(uv, scale(ONE, -a))

    leading = multiply(u_minus_v, u_minus_v)
    linear = scale(add(multiply(u_plus_v, add(uv, scale(ONE, a))), scale(ONE, 2 * b)), -2)
    constant = add(multiply(uv_minus_a, uv_minus_a), scale(u_plus_v, -4 * b))
    return [leading, linear, constant]


def sylvester_s4(a, b, u, v, w, t):
    old = semaev_quadratic(a, b, u, v)
    new = semaev_quadratic(a, b, w, t)
    zero = {}
    matrix = [old + [zero], [zero] + old, new + [zero], [zero] + new]
    determinant = zero
    for columns in permutations(range(4)):
        inversions = sum(columns[i] > columns[j] for i in range(4) for j in range(i + 1, 4))
        term = scale(ONE, (-1) ** inversions)
        for row, column in enumerate(columns):
            term = multiply(term, matrix[row][column])
        determinant = add(determinant, term)
    return determinant


def check_s4(a, b, term_count):
    polynomial = sylvester_s4(a, b, Z, W, X, T)
    alternative_grouping = sylvester_s4(a, b, X, Z, W, T)
    degrees = tuple(max(exponents[i] for exponents in polynomial) for i in range(4))
    corner = polynomial[(4, 4, 4, 0)]
    assert polynomial == alternative_grouping, (a, b)
    assert degrees == (4, 4, 4, 4) and corner == 1, (a, b, degrees, corner)
    assert len(polynomial) == term_count, (a, b, len(polynomial))
    print(f"S4 A={a} B={b} terms={len(polynomial)} degrees={degrees} corner={corner}")


def main():
    subset_cases = [
        (2, 4, 1, 65534, Fraction(7, 24)),
        (2, 4, 2, 65534, Fraction(1, 12)),
        (3, 2, 1, 254, Fraction(1, 12)),
    ]
    for dimension, side, step, expected_count, expected_maximum in subset_cases:
        count, maximum = check_subsets(dimension, side, step)
        assert (count, maximum) == (expected_count, expected_maximum)

    for a, b, term_count in [(0, 7, 191), (3, 5, 439), (0, 0, 35)]:
        check_s4(a, b, term_count)


if __name__ == "__main__":
    main()
