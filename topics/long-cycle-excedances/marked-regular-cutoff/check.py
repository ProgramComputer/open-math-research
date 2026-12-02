"""Reproduce both determinant lower bounds with rational outward rounding."""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt

SCALE = 10**12
FIRST_OMITTED = 33
EXPONENT = 16
LOAD = Q(6, 5)


def round_up(value):
    return Q(-(-value * SCALE // 1), SCALE)


def convolution(left, right):
    return [
        round_up(sum(left[s - j] * right[j] for j in range(min(s + 1, len(right)))))
        for s in range(len(left))
    ]


def determinant_bound(height, lower, upper):
    cutoff = (height + upper - 1) // upper
    assert cutoff >= 100 and 2 * EXPONENT <= cutoff - 1
    # A rational lower bound for k sin(theta).
    angle_load = Q(isqrt((SCALE**2 * LOAD * cutoff / upper) // 1), SCALE)
    assert angle_load > 0
    maximum_bin = 2 * upper
    poles = range(2 - FIRST_OMITTED, FIRST_OMITTED, 2)

    @lru_cache(maxsize=None)
    def kernel(pole, length):
        base = 1 + Q(pole**2 - 1, 2 * EXPONENT) * LOAD * length / upper
        return round_up(base**(-EXPONENT))

    first_length = 1 - Q(1, cutoff)
    assert (FIRST_OMITTED**2 + 1) * LOAD * first_length >= 2 * EXPONENT * upper
    tail = 2 * FIRST_OMITTED**3 * kernel(FIRST_OMITTED, first_length)
    omitted_mass = Q(11, 4) * tail / (2 * angle_load)
    uniform_gap = (sum(kernel(p, first_length) for p in poles) + tail) / 2
    exponent = Q(11, 4) * uniform_gap / angle_load
    assert 0 <= exponent < 16 and 0 <= omitted_mass < 1
    uniform_product = round_up((1 - exponent / 16)**(-16))
    missing = uniform_product * omitted_mass / (1 - omitted_mass)

    def all_atoms(gap):
        return max(
            upper / LOAD * gap * (gap / angle_load)**(count - 1) / factorial(count)
            for count in range(lower - 1, upper + 1)
        )

    principal = far_value = regular_jump = marked_cutoff = atomic_cutoff = Q(0)
    for distinguished in poles:
        product = [Q(1)] + [Q(0)] * maximum_bin
        gap = tail / 2
        for pole in poles:
            if pole == distinguished:
                continue
            distance = abs(pole - distinguished)
            gap += kernel(pole, first_length) / distance
            primitive = [Q(1), round_up(kernel(pole, first_length) / (angle_load * distance))]
            for b in range(2, maximum_bin + 1):
                h = b - 1
                mass = (Q(1, 2) + Q(1, cutoff)) if b == 2 else Q(1, 2 * factorial(h))
                primitive.append(round_up(
                    mass * kernel(pole, h - Q(1, cutoff)) / (angle_load * distance)
                ))
            product = convolution(product, primitive)

        for b, mass in enumerate(product):
            if b > 2 * (upper - 1 + Q(1, cutoff)):
                continue
            residual = max(1, lower - b)
            probability = Q(4, 7) if residual >= 2 else Q(1)
            radial = kernel(distinguished, residual if b else upper)
            if abs(distinguished) == 1:
                if b:
                    principal += mass * probability
            else:
                far_value += mass * probability * abs(distinguished) * radial
            jump = Q(1, 2 * factorial(residual)) if residual >= 2 else Q(1)
            regular_jump += mass * jump * radial / angle_load

        if abs(distinguished) == 1:
            principal += missing
        else:
            far_value += abs(distinguished) * kernel(distinguished, 1) * missing
        regular_jump += kernel(distinguished, 1) * missing / angle_load
        marked_cutoff += kernel(distinguished, 1) * gap * (sum(product) + missing) / angle_load**2
        atomic_cutoff += kernel(distinguished, 1) * all_atoms(gap)

    far_value += tail * uniform_product
    regular_jump += tail * uniform_product / angle_load
    marked_cutoff += tail * uniform_gap * uniform_product / angle_load**2
    atomic_cutoff += tail * all_atoms(uniform_gap)
    costs = tuple(map(round_up, (principal, far_value, regular_jump, marked_cutoff, atomic_cutoff)))
    return Q(547, 500) - sum(costs), costs


if __name__ == '__main__':
    for lower, upper, floor in [(4, 5, 162865), (5, 6, 85587)]:
        margin, costs = determinant_bound(600, lower, upper)
        assert margin > Q(floor, 10**6)
        print(f'aspect [{lower},{upper}], margin floor {margin * 10**6 // 1} millionths')
        print('cost ceilings in millionths', [-(-c * 10**6 // 1) for c in costs])
