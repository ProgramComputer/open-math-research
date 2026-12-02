"""Exact fixed-point evaluation for the marked occupation determinant scout."""

from fractions import Fraction
from functools import cache
from math import factorial, isqrt

CUTOFF = 250
LOAD = Fraction(6, 5)
SCALE = 10**12
FIRST_OMITTED = 33
EXPONENT = 16
PRINCIPAL_LOWER = Fraction(547, 500)
POLES = range(2 - FIRST_OMITTED, FIRST_OMITTED, 2)
EXPECTED_MARGIN_BILLIONTHS = (
    607044677, 588837945, 557258773, 518554591, 475914720,
    430931179, 384370292, 336501261, 287190111, 235765732,
)


def ceiling(value):
    return -(-value.numerator // value.denominator)


def grid_upper(value):
    return Fraction(ceiling(SCALE * value), SCALE)


def convolution(left, right):
    """Multiply grid coefficients, truncating to the length of left."""
    result = [0] * len(left)
    for i, x in enumerate(left):
        for j, y in enumerate(right[:len(left) - i]):
            result[i + j] += x * y
    return [(value + SCALE - 1) // SCALE for value in result]


def bin_mass(bin_index):
    if bin_index == 1:
        return Fraction(1)
    if bin_index == 2:
        return Fraction(1, 2) + Fraction(1, CUTOFF)
    return Fraction(1, 2 * factorial(bin_index - 1))


def jump_cap(residual):
    if residual == 1:
        return Fraction(1)
    return Fraction(1, 2 * factorial(residual))


def slab_costs(lower):
    upper = lower + 1
    angle_load = Fraction(isqrt((SCALE**2 * LOAD * CUTOFF) // upper), SCALE)
    first_length = 1 - Fraction(1, CUTOFF)
    assert angle_load > 0
    assert 2 * EXPONENT + 1 <= CUTOFF
    assert (FIRST_OMITTED**2 + 1) * LOAD * first_length >= 2 * EXPONENT * upper

    @cache
    def kernel(pole, length):
        base = 1 + Fraction(pole * pole - 1, 2 * EXPONENT) * LOAD * length / upper
        return grid_upper(base ** (-EXPONENT))

    tail = 2 * FIRST_OMITTED**3 * kernel(FIRST_OMITTED, first_length)
    gap_cap = (sum(kernel(pole, first_length) for pole in POLES) + tail) / 2
    primitive_mass = Fraction(11, 4) / angle_load
    omitted = primitive_mass * tail / 2
    y = primitive_mass * gap_cap
    assert 0 <= omitted < 1 and 0 <= y < 16
    full_product = grid_upper((1 - y / 16) ** (-16))
    products_using_omitted = full_product * omitted / (1 - omitted)

    def all_cutoff_cost(gap):
        return max(
            (upper / LOAD) * gap * (gap / angle_load) ** (h - 1) / factorial(h)
            for h in range(lower, upper + 1)
        )

    principal = far = jump = marked = atomic = Fraction(0)
    for a in POLES:
        bins = [SCALE] + [0] * (2 * upper)
        companion_poles = [p for p in POLES if p != a]
        for p in companion_poles:
            coefficient_cap = [
                bin_mass(b) * kernel(p, max(1, b - 1) - Fraction(1, CUTOFF))
                / (angle_load * abs(p - a))
                for b in range(1, len(bins))
            ]
            primitive = [SCALE] + [ceiling(SCALE * cap) for cap in coefficient_cap]
            bins = convolution(bins, primitive)

        gap = tail / 2 + sum(kernel(p, first_length) / abs(p - a) for p in companion_poles)
        for b, bin_ticks in enumerate(bins):
            mass = Fraction(bin_ticks, SCALE)
            if b <= 2 * (upper - 1 + Fraction(1, CUTOFF)):
                residual = max(1, lower - b)
                d_cap = Fraction(1) if residual == 1 else Fraction(4, 7)
                radial = kernel(a, residual if b else upper)
                if abs(a) == 1:
                    if b:
                        principal += mass * d_cap
                else:
                    far += mass * d_cap * abs(a) * radial
                jump += mass * jump_cap(residual) * radial / angle_load
            if b <= 2 * (upper - 2 + Fraction(1, CUTOFF)):
                marked_residual = max(1, lower - 1 - b)
                mark_length = marked_residual - Fraction(1, CUTOFF)
                mark_gap = tail / 2 + sum(
                    kernel(p, mark_length) / abs(p - a) for p in companion_poles
                )
                marked += (kernel(a, 1) * mass * mark_gap * jump_cap(marked_residual)
                           / angle_load**2)

        if abs(a) == 1:
            principal += products_using_omitted
        else:
            far += abs(a) * kernel(a, 1) * products_using_omitted
        jump += kernel(a, 1) * products_using_omitted / angle_load
        marked += kernel(a, 1) * gap * products_using_omitted / angle_load**2
        atomic += kernel(a, 1) * all_cutoff_cost(gap)

    far += tail * full_product
    jump += tail * full_product / angle_load
    marked += tail * gap_cap * full_product / angle_load**2
    atomic += tail * all_cutoff_cost(gap_cap)
    return tuple(grid_upper(cost) for cost in (principal, far, jump, marked, atomic))


if __name__ == "__main__":
    for lower, expected in enumerate(EXPECTED_MARGIN_BILLIONTHS, start=6):
        costs = slab_costs(lower)
        margin = PRINCIPAL_LOWER - sum(costs)
        floor = (10**9 * margin) // 1
        assert floor == expected and margin > 0
        print(f"[{lower},{lower + 1}] {floor} "
              f"{[ceiling(10**9 * cost) for cost in costs]}")
