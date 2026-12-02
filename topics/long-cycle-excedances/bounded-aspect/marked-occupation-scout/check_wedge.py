"""Exact scalar replay from the first middle sample at cutoffs below 200."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import factorial, floor, isqrt

from check import (EXPONENT, FIRST_OMITTED, POLES, PRINCIPAL_LOWER, SCALE,
                   ceiling, convolution, grid_upper)

PI_LOW = Q(333, 106)
PI_HIGH = Q(355, 113)
BIN_DIVISOR = 4
MIN_MARGIN = Q(1, 200)
CUTOFF_BANDS = ((65, 79), (80, 99), (100, 124), (125, 149), (150, 174), (175, 199))
SIGNED_POLES = (-5, -3, -1, 3, 5)


def slab_support(size_lo, size_hi, lower, upper, cutoff_lo, cutoff_hi):
    """The actual size span, smallest cutoff and count in this half-open slab."""
    sizes = []
    for n in range(size_lo, size_hi + 1):
        # Adjacent aspect intervals share their endpoint only at 15.
        first_cutoff = ceiling(n / upper) if upper == 15 else floor(n / upper) + 1
        k_min = max(cutoff_lo, first_cutoff)
        k_max = min(cutoff_hi, floor(n / lower))
        if k_min <= k_max:
            sizes.append((n, k_min, k_max - k_min + 1))
    if sizes:
        return sizes[0][0], sizes[-1][0], min(k for _, k, _ in sizes), sum(
            count for _, _, count in sizes
        )
    return None


def loads(size_lo, size_hi, cutoff, upper, rank):
    """Lower bounds for kS, kS² and nS² from the left endpoint to the center."""
    correction = 1 - (rank * PI_LOW / size_lo)**2 / 6
    scale = rank * PI_LOW * correction
    cutoff_per_size = max(Q(cutoff, size_hi), 1 / upper)
    assert 0 < correction < 1
    return scale * cutoff_per_size, scale**2 * cutoff_per_size / size_hi, scale**2 / size_hi


def positive_sine_cap(lo, hi):
    """Upper bound for the positive part of sin(πx) on [lo,hi]."""
    distance = max(
        min(hi - 2 * period, 2 * period + 1 - lo)
        for period in range(floor(lo / 2), floor(hi / 2) + 1)
    )
    return min(Q(1), PI_HIGH * max(Q(0), distance))


def signed_caps(lower, upper, size_lo, size_hi, rank):
    caps = {}
    for pole in SIGNED_POLES:
        modulus = abs(pole)
        gap = abs(pole - 1)
        angular_defect = (
            Q(modulus**3, 3) * PI_HIGH**2 * (rank + 1)**3 / (lower * size_lo**2)
            if modulus > 1 else 0
        )
        for b in range(4, 9):
            degree_lo = Q(1) if b == 4 else Q(b - 1, 4)
            degree_hi = Q(b, 4)
            lo = gap * degree_lo * rank / upper - Q(modulus * rank, size_lo)
            lo -= degree_hi * angular_defect
            hi = gap * degree_hi * (rank + 1) / lower - Q(modulus * (rank + 1), size_hi)
            shift = 0 if b == 4 else 1
            caps[pole, b] = positive_sine_cap(lo + shift, hi + shift)
    return caps


def regular_cap(residual):
    return Q(1, 2 * factorial(floor(residual))) if residual >= 2 else 1 / residual


def primitive_bin_mass(b, cutoff):
    if b == 4:
        return Q(1)
    if b <= 8:
        ordinary = 1 / (Q(b - 1, 4) - Q(1, cutoff)) - Q(4, b)
        return ordinary + (Q(1, 4 * cutoff) if b == 8 else 0)
    return (Q(1, 4) + Q(1, cutoff)) / (2 * factorial((b - 1) // 4))


def exponential_coefficients(linear):
    """An upwards-rounded coefficient envelope for exp(sum l[b] x^b)."""
    result = [SCALE] + [0] * (len(linear) - 1)
    for b in range(4, len(linear)):
        denominator = b * SCALE
        numerator = sum(j * linear[j] * result[b - j] for j in range(4, b + 1))
        result[b] = (numerator + denominator - 1) // denominator
    return result


def exact_margin(cutoff, lower, upper, angle_load, cutoff_sine_sq, size_sine_sq, caps=None):
    exponent = EXPONENT
    first_length = 1 - Q(1, cutoff)
    assert 2 * exponent + 1 <= cutoff and size_sine_sq >= Q(6, 5)
    assert angle_load > 0 and cutoff_sine_sq > 0
    assert (FIRST_OMITTED**2 + 1) * cutoff_sine_sq * first_length >= 2 * exponent

    @cache
    def kernel(pole, load):
        return grid_upper((1 + (pole * pole - 1) * load / (2 * exponent))**(-exponent))

    def radial(pole, length):
        return kernel(abs(pole), cutoff_sine_sq * length)

    first = {p: radial(p, first_length) for p in POLES}
    tail = 2 * FIRST_OMITTED**3 * radial(FIRST_OMITTED, first_length)
    uniform_gap = (sum(first.values()) + tail) / 2
    log_cap = Q(11, 4) * uniform_gap / angle_load
    omitted = Q(11, 4) * tail / (2 * angle_load)
    assert 0 <= log_cap < 16 and 0 <= omitted < 1
    full_product = grid_upper((1 - log_cap / 16)**(-16))
    using_omitted = full_product * omitted / (1 - omitted)

    def all_cutoff_cost(gap):
        return max(
            gap / cutoff_sine_sq * (gap / angle_load)**(h - 1) / factorial(h)
            for h in range(floor(lower), floor(upper) + 1)
        )

    maximum_bin = floor(5 * (upper - 1 + Q(1, cutoff)))
    marked_bin = floor(5 * (upper - 2 + Q(1, cutoff)))
    bin_mass = [Q(0)] * 4 + [primitive_bin_mass(b, cutoff) for b in range(4, maximum_bin + 1)]
    bin_length = [Q(0)] * 4 + [first_length] + [
        Q(b - 1, BIN_DIVISOR) - Q(1, cutoff) for b in range(5, maximum_bin + 1)
    ]
    high = Q(4, 7) if cutoff >= 100 else Q(59, 100)
    principal = far = jump = marked = atomic = Q(0)
    # Conjugate symmetry supplies the same costs at negative distinguished poles.
    for a in (p for p in POLES if p > 0):
        gaps = [(p, abs(p - a)) for p in POLES if p != a]
        separate = [(p, d) for p, d in gaps if caps is not None and a == 1 and p in (-1, 3)]
        other = [(p, d) for p, d in gaps if (p, d) not in separate]
        gap = tail / 2 + sum(first[p] / d for p, d in gaps)
        other_gap = tail / 2 + sum(first[p] / d for p, d in other)
        linear = [0] * 4 + [ceiling(SCALE * other_gap / angle_load)]
        for b in range(5, maximum_bin + 1):
            coefficient = bin_mass[b] * sum(radial(p, bin_length[b]) / d for p, d in other)
            linear.append(ceiling(SCALE * coefficient / angle_load))
        coefficients = exponential_coefficients(linear)
        for p, d in separate:
            primitive = [SCALE] + [0] * 3 + [
                ceiling(SCALE * bin_mass[b] * radial(p, bin_length[b]) / (d * angle_load))
                for b in range(4, maximum_bin + 1)
            ]
            coefficients = convolution(coefficients, primitive)

        for b, count in enumerate(coefficients):
            mass = Q(count, SCALE)
            residual = max(Q(1), lower - Q(b, BIN_DIVISOR))
            probability = max(high, 1 / residual) if residual < 2 else high
            power = radial(a, residual) if b else kernel(a, size_sine_sq)
            if a == 1 and b:
                saving = Q(0)
                if caps is not None and 4 <= b <= 8:
                    # At 2k the sign is positive. Only reduce the earlier negative block.
                    signed_mass = bin_mass[b] - (Q(1, 4 * cutoff) if b == 8 else 0)
                    saving = signed_mass * sum(
                        radial(p, bin_length[b]) * (1 - caps.get((p, b), Q(1))) / d
                        for p, d in gaps
                    ) / angle_load
                    assert 0 <= saving <= mass
                principal += (mass - saving) * probability
            elif a > 1:
                far += mass * probability * a * power
            jump += mass * regular_cap(residual) * power / angle_load
            if b <= marked_bin:
                forced = max(Q(1), lower - 1 - Q(b, BIN_DIVISOR))
                marked_gap = tail / 2 + sum(
                    radial(p, forced - Q(1, cutoff)) / d for p, d in gaps
                )
                marked += radial(a, 1) * mass * marked_gap * regular_cap(forced) / angle_load**2

        if a == 1:
            principal += using_omitted
        else:
            far += a * radial(a, 1) * using_omitted
        jump += radial(a, 1) * using_omitted / angle_load
        marked += radial(a, 1) * gap * using_omitted / angle_load**2
        atomic += radial(a, 1) * all_cutoff_cost(gap)

    costs = (2 * principal, 2 * far + tail * full_product, 2 * jump + tail * full_product / angle_load,
             2 * marked + tail * uniform_gap * full_product / angle_load**2,
             2 * atomic + tail * all_cutoff_cost(uniform_gap))
    return PRINCIPAL_LOWER - sum(map(grid_upper, costs))


def main():
    unsigned_pair_counts = Counter()
    signed_cell_count = signed_box_count = 0
    unsigned_min = signed_min = Q(2)
    minimum_count = sum(min(199, n // 6) - (n + 14) // 15 + 1 for n in range(1000, 2986))
    for H in range(11, 20):
        size_lo = max(1000, (400 * H**2 + 48) // 49)
        size_hi = min(3000, (400 * (H + 1)**2 + 48) // 49 - 1)
        assert H == isqrt(49 * size_lo) // 20 == isqrt(49 * size_hi) // 20
        for aspect_bin in range(24, 60):
            lower, upper = Q(aspect_bin, 4), Q(aspect_bin + 1, 4)
            for cutoff_lo, cutoff_hi in CUTOFF_BANDS:
                box = slab_support(size_lo, size_hi, lower, upper, cutoff_lo, cutoff_hi)
                if box is None:
                    continue
                lo, hi, cutoff, count = box
                for shift in range(4):
                    rank = H + 1 + shift
                    margin = exact_margin(cutoff, lower, upper, *loads(lo, hi, cutoff, upper, rank))
                    if margin > MIN_MARGIN:
                        unsigned_pair_counts[shift] += count
                        unsigned_min = min(unsigned_min, margin)
                        break
                    caps = signed_caps(lower, upper, lo, hi, rank)
                    margin = exact_margin(cutoff, lower, upper,
                                          *loads(lo, hi, cutoff, upper, rank), caps=caps)
                    assert margin > Q(4, 100), (H, lower, cutoff, rank, margin)
                    signed_cell_count += count
                    signed_box_count += 1
                    signed_min = min(signed_min, margin)
                else:
                    raise AssertionError((H, lower, cutoff))

    assert unsigned_pair_counts == {0: 110848, 1: 12917, 2: 4494, 3: 975}
    assert sum(unsigned_pair_counts.values()) == minimum_count == 129234
    assert signed_cell_count == 24830 and signed_box_count == 114
    assert unsigned_min == Q(297660509, 40000000000)
    assert signed_min == Q(9210320959, 200000000000)
    print("Unsigned entrance shifts and pair counts", sorted(unsigned_pair_counts.items()))
    print("Minimum unsigned margin", unsigned_min)
    print("Signed cells", signed_cell_count, "signed boxes", signed_box_count)
    print("Minimum signed margin", signed_min)


if __name__ == "__main__":
    main()
