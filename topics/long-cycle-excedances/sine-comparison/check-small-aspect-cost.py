"""Replay the candidate small-aspect cost with the existing upper-six tables."""

from fractions import Fraction
from math import ceil, factorial, floor
from pathlib import Path
from runpy import run_path
import re


HERE = Path(__file__).resolve().parent
BASE = run_path(str(HERE / "check-coarse-cost.py"))
RADIUS = Fraction(73, 4)
SCALE = BASE["PRODUCT_SCALE"]
SLAB_UPPER = 6
STAR = Fraction(BASE["star_numerator"](SLAB_UPPER, 1666), 256)


def old_table():
    counts, lower_linear = BASE["rounded_counts"](4, SLAB_UPPER, RADIUS, STAR)
    source = (HERE.parent / "lean/paired-profile/CoarseProductData0.lean").read_text()
    literal = re.search(r"def coarseQ0 : Array ℕ := #\[([\d,\s]+)\]", source)
    assert literal and [int(s) for s in literal[1].split(",")] == counts
    return counts, lower_linear


def rounded_costs(lower, upper, u_cap, counts, lower_linear):
    assert lower in (2, 3) and upper == lower + 1
    # From (k sin θ)^2 >= 12000 / upper^2 on the stated middle-angle range.
    assert u_cap > 0 and (RADIUS * upper / u_cap)**2 <= 12000
    principal = Fraction(1, 10000)
    other = regular = multiple = Fraction(0)
    for b, count in enumerate(counts):
        mass = Fraction(count, SCALE)
        block = max(0, lower - (b + 3) // 4)
        principal += 2 * mass * BASE["principal_error"](min(40, block))
        if b > 5 * (SLAB_UPPER - 1):
            continue
        shape = max(Fraction(1, SLAB_UPPER), 1 - Fraction(b, 4 * lower))
        zeroth, first = BASE["moments"](BASE["round_shape"](shape))
        other += mass * first * (Fraction(4, 7) if b + 8 <= 4 * lower else 1)
        weight = Fraction(1, 2 * factorial(block)) if block >= 2 else 1
        regular += mass * weight * zeroth / RADIUS
        if 4 * (lower - 1) < b <= 5 * (upper - 1):
            gap = count - lower_linear[b]
            assert gap >= 0
            multiple += u_cap * RADIUS * upper * Fraction(5, 6) * Fraction(gap, SCALE) * zeroth
    outer, _ = BASE["moments"](BASE["round_shape"](Fraction(1, SLAB_UPPER)))
    single_weight = Fraction(1) if lower == 2 else Fraction(1, 4)
    single = outer * STAR * single_weight / RADIUS**2
    caps = tuple(ceil(10**6 * cost) for cost in (principal, other, regular, single, multiple))
    return caps, floor(Fraction(54, 55) * 10**6) - sum(caps)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    tables = old_table()
    for lower, upper, factor, expected in (
        (2, 3, Fraction(1, 2), 19697),
        (3, 4, Fraction(73, 109), 145673),
    ):
        caps, margin = rounded_costs(lower, upper, factor, *tables)
        assert margin == expected
        print(lower, upper, "upward costs in millionths", *caps, "margin floor", margin)
