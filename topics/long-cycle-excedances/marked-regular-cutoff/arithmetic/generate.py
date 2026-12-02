"""Reify the pinned occupation result rows as small Lean arithmetic certificates."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import cache
import json
from math import ceil, factorial, floor, isqrt
from pathlib import Path

SCALE = 10**10
FIRST_OMITTED = 33
POLES = tuple(range(2 - FIRST_OMITTED, FIRST_OMITTED, 2))
COSTS = ("principal", "far_value", "regular_jump", "marked_cutoff", "cutoff_atoms")
REGIONS = {"first_boundary": 1, "three_to_four": 4, "large_cutoff": 14, "finite_high_angle": 127}


def degree_mass(b, cutoff):
    if b == 4:
        return Q(1)
    if b <= 8:
        return 1 / (Q(b - 1, 4) - Q(1, cutoff)) - Q(4, b) + (
            Q(1, 4 * cutoff) if b == 8 else 0
        )
    return (Q(1, 4) + Q(1, cutoff)) / (2 * factorial((b - 1) // 4))


def reify(row):
    lower, upper = Q(row["lower_aspect"]), Q(row["upper_aspect"])
    cutoff, cap = row["min_cutoff"], row["max_cutoff"] or 0
    min_angle = row["min_k_sin"]
    exponent = min(16, (cutoff - 1) // 2)
    load = max(Q(6, 5), lower * min_angle**2 / cap) if min_angle else Q(6, 5)
    angle = max(Q(min_angle), Q(isqrt(floor(SCALE**2 * load * cutoff / upper)), SCALE))
    assert exponent == row["kernel_exponent"]
    assert load == Q(row["load_floor"]) and angle == Q(row["k_sin_floor"])
    last = floor(5 * (upper - 1 + Q(1, cutoff)))

    @cache
    def radial(pole, length):
        base = 1 + (pole * pole - 1) * load * length / (2 * exponent * upper)
        return Q(ceil(SCALE * base**(-exponent)), SCALE)

    tail = 2 * FIRST_OMITTED**3 * radial(FIRST_OMITTED, 1 - Q(1, cutoff))
    linear_rows, exponential_rows = [], []
    for a in range(1, FIRST_OMITTED, 2):
        linear = [0] * 4
        for b in range(4, last + 1):
            length = max(Q(1), Q(b - 1, 4)) - Q(1, cutoff)
            gap = tail / 2 + sum(radial(p, length) / abs(p - a) for p in POLES if p != a)
            linear.append(ceil(SCALE * degree_mass(b, cutoff) * gap / angle))
        product = [SCALE]
        for b in range(1, last + 1):
            denominator = b * SCALE
            numerator = sum(j * linear[j] * product[b - j] for j in range(4, b + 1))
            product.append((numerator + denominator - 1) // denominator)
        linear_rows.append(linear)
        exponential_rows.append(product)
    return (lower, upper, cutoff, cap, min_angle, angle), linear_rows, exponential_rows


def array(rows):
    return "#[\n" + ",\n".join(
        "  #[" + ",\n    ".join(
            ", ".join(map(str, row[i:i+12])) for i in range(0, len(row), 12)
        ) + "]"
        for row in rows
    ) + "\n]"


def emit(index, row, output):
    parameters, linear, exponent = reify(row)
    costs = [row["costs_in_scale_units"][key] for key in COSTS]
    margin = row["margin_floor_millionths"]
    assert margin > 0
    namespace = f"OpenMathResearch.LongCycleExcedances.OccupationCertificate.Row{index:03d}"
    path = output / f"OccupationSlab{index:03d}.lean"
    path.write_text(f"""import OccupationCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 60000

namespace {namespace}

def slab : Slab := ⟨{", ".join(map(str, parameters))}⟩

def linear : Array (Array ℕ) := {array(linear)}

def q : Array (Array ℕ) := {array(exponent)}

def caps : Costs ℕ := ⟨{", ".join(map(str, costs))}⟩

def certificate : SlabCertificate slab :=
  certificateOfChecks slab linear q caps {margin}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms certificate
end {namespace}
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--start", type=int, default=0, help="first emitted row, zero-based")
    parser.add_argument("--stop", type=int, default=146, help="one past the last emitted row")
    args = parser.parse_args()
    data = json.loads(args.fixture.read_text())
    rows = data["slabs"]
    assert data["scale"] == SCALE and Counter(row["region"] for row in rows) == REGIONS
    assert 0 <= args.start < args.stop <= len(rows)
    args.output.mkdir(parents=True, exist_ok=True)
    for i in range(args.start, args.stop):
        emit(i, rows[i], args.output)


if __name__ == "__main__":
    main()
