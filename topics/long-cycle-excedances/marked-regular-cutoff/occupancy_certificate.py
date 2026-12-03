"""Exact upper costs for the full finite-pole determinant at bounded aspect."""
import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
import json
from math import ceil, factorial, floor, isqrt

SCALE = 10**10
FIRST_OMITTED = 33
RETAINED = tuple(range(2 - FIRST_OMITTED, FIRST_OMITTED, 2))
COST_NAMES = ("principal", "far_value", "regular_jump", "marked_cutoff", "cutoff_atoms")


@dataclass(frozen=True)
class Slab:
    lower: Q
    upper: Q
    min_cutoff: int
    max_cutoff: int = 0
    min_angle_load: int = 0

    def __post_init__(self):
        assert 2 <= self.lower <= self.upper and self.min_cutoff >= 9
        if self.min_angle_load:
            assert self.max_cutoff >= self.min_cutoff


def units(value):
    return ceil(value * SCALE)


def exp_coefficients(linear):
    """Integer upper bounds for exp(sum linear[b]/SCALE * x**b)."""
    assert not any(linear[:4])
    result = [SCALE]
    for degree in range(1, len(linear)):
        numerator = sum(
            j * linear[j] * result[degree - j] for j in range(4, degree + 1)
        )
        result.append(-(-numerator // (degree * SCALE)))
    return result


def regular_weight(length):
    if length >= 2:
        return Q(1, 2 * factorial(floor(length)))
    return 1 / length


def degree_mass(index, cutoff):
    if index == 4:
        return Q(1)
    degree_floor = Q(index - 1, 4)
    if index <= 8:
        telescoped = 1 / (degree_floor - Q(1, cutoff)) - Q(4, index)
        return telescoped + (Q(1, 4 * cutoff) if index == 8 else 0)
    return (Q(1, 4) + Q(1, cutoff)) / (2 * factorial((index - 1) // 4))


def certify(slab, angle_floor=None):
    lo, hi, cutoff = Q(slab.lower), Q(slab.upper), slab.min_cutoff
    exponent = min(16, (cutoff - 1) // 2)
    load = Q(6, 5)
    if slab.min_angle_load:
        load = max(load, lo * slab.min_angle_load**2 / slab.max_cutoff)
    angle = max(Q(slab.min_angle_load), Q(isqrt(floor(SCALE**2 * load * cutoff / hi)), SCALE))
    if angle_floor is not None:
        angle = Q(angle_floor)
    assert angle > 0 and (angle <= slab.min_angle_load or angle**2 * hi <= load * cutoff)

    @cache
    def kernel(pole, length):
        base = 1 + (pole**2 - 1) * load * length / (2 * exponent * hi)
        return Q(units(base**(-exponent)), SCALE)

    first_length = 1 - Q(1, cutoff)
    assert (FIRST_OMITTED**2 + 1) * load * first_length >= 2 * exponent * hi
    tail = 2 * FIRST_OMITTED**3 * kernel(FIRST_OMITTED, first_length)
    uniform_gap = (sum(kernel(p, first_length) for p in RETAINED) + tail) / 2
    total_mass = Q(11, 4) * uniform_gap / angle
    assert 0 <= total_mass < 16
    uniform_product = (1 - total_mass / 16)**(-16)

    @cache
    def gap(center, length):
        return tail / 2 + sum(
            kernel(p, length) / abs(p - center) for p in RETAINED if p != center
        )

    def atom_cost(star):
        return max(
            hi / load * star * (star / angle)**(h - 1) / factorial(h)
            for h in range(floor(lo), floor(hi) + 1)
        )

    last = floor(5 * (hi - 1 + Q(1, cutoff)))
    last_marked = floor(5 * (hi - 2 + Q(1, cutoff)))
    probability = Q(4, 7) if cutoff >= 100 else Q(59, 100) if cutoff >= 22 else Q(61, 100)
    principal = Q(0)
    far = tail * uniform_product
    regular = tail * uniform_product / angle
    marked = tail * uniform_gap * uniform_product / angle**2
    atoms = tail * atom_cost(uniform_gap)

    # The negative distinguished pole has the identical upper cost.
    for center in range(1, FIRST_OMITTED, 2):
        linear = [0] * (last + 1)
        for b in range(4, last + 1):
            length = max(Q(1), Q(b - 1, 4)) - Q(1, cutoff)
            linear[b] = units(degree_mass(b, cutoff) * gap(center, length) / angle)
        for b, coefficient in enumerate(exp_coefficients(linear)):
            mass = Q(2 * coefficient, SCALE)
            residual = max(Q(1), lo - Q(b, 4))
            prob = max(probability, 1 / residual)
            radial = kernel(center, residual if b else hi)
            if center == 1 and b:
                principal += mass * prob
            if center > 1:
                far += mass * center * radial * prob
            regular += mass * regular_weight(residual) * radial / angle
            if b <= last_marked:
                forced = max(Q(1), lo - 1 - Q(b, 4))
                marked += (mass * kernel(center, Q(1)) * regular_weight(forced)
                           * gap(center, forced - Q(1, cutoff)) / angle**2)
        atoms += 2 * kernel(center, Q(1)) * atom_cost(gap(center, first_length))

    costs = list(map(units, (principal, far, regular, marked, atoms)))
    baseline = Q(1) if lo < 3 else Q(547, 500)
    margin = baseline - Q(sum(costs), SCALE)
    assert margin > 0, (slab, costs, margin)
    return {
        "lower_aspect": str(lo), "upper_aspect": str(hi), "min_cutoff": cutoff,
        "max_cutoff": slab.max_cutoff or None, "min_k_sin": slab.min_angle_load,
        "load_floor": str(load), "k_sin_floor": str(angle), "kernel_exponent": exponent,
        "costs_in_scale_units": dict(zip(COST_NAMES, costs)),
        "margin_floor_millionths": floor(10**6 * margin),
    }


def regions():
    yield "first_boundary", Slab(3 - Q(1, 83), Q(3), 84)
    for i in range(12, 16):
        yield "three_to_four", Slab(Q(i, 4), Q(i + 1, 4), ceil(Q(1004, i + 1)))
    for lower in range(4, 18):
        yield "large_cutoff", Slab(Q(lower), Q(lower + 1), 250)
    for lower in range(4, 20):
        upper = lower + 1
        start = ceil(Q(251, upper))
        while start <= 999 // lower:
            end = min(999 // lower, max(start + 3, 6 * start // 5))
            yield "finite_high_angle", Slab(Q(lower), Q(upper), start, end, 7 if upper <= 7 else 5)
            start = end + 1


def cutoff_200_regions():
    for lower in range(6, 15):
        yield "supplemental_cutoff_200", Slab(Q(lower), Q(lower + 1), 200)


def adaptive_cutoff_regions():
    cutoffs = (72, 72, 74, 79, 87, 98, 105, 119, 134, 149, 166, 184, 203, 223)
    for lower, cutoff in enumerate(cutoffs, start=4):
        yield "adaptive_cutoff", Slab(Q(lower), Q(lower + 1), cutoff)


def records(selected_regions=regions):
    return [{"region": name, **certify(slab)} for name, slab in selected_regions()]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true")
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--cutoff-200", action="store_true", help="check the nine supplemental slabs")
    choices.add_argument("--adaptive-cutoff", action="store_true", help="check the aspect-dependent lower cutoffs")
    args = parser.parse_args()
    selected = adaptive_cutoff_regions if args.adaptive_cutoff else cutoff_200_regions if args.cutoff_200 else regions
    rows = records(selected)
    if args.json:
        print(json.dumps({"scale": SCALE, "slabs": rows}, indent=2))
    else:
        for group in dict.fromkeys(row["region"] for row in rows):
            margins = [r["margin_floor_millionths"] for r in rows if r["region"] == group]
            print(group, len(margins), "minimum margin in millionths", min(margins))
