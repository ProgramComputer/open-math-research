"""Reduce all archived phase comparisons to degree-sixteen integer inequalities."""
import argparse
from fractions import Fraction
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
PLACEMENT = runpy.run_path(str(HERE / "check-phase-placements.py"))
BITS = PLACEMENT["BITS"]
DEN = 10**9
LOG_LO = 693147180
LOG_HI = 693147181
POWER = 16


def upward(a, b):
    return -((-a)//b)


def bounded_dyadic(value, roundup):
    if not value:
        return 0, 0
    shift = max(0, value.bit_length() - 8)
    z = upward(value, 1 << shift) if roundup else value >> shift
    e = BITS - shift
    if z << shift != value:
        assert (z << shift > value) == roundup
    return (z // 2, e - 1) if z == 256 else (z, e)


def fence(angle, lower, upper):
    a, b = angle.numerator, angle.denominator
    assert a > 0 and 7*a <= b
    # m log(2)/16 <= low <= height <= high <= M log(2)/16.
    low = 1/angle - Fraction(7, 2)*angle
    high = 1/angle - 3*angle
    m = int(POWER*low*DEN/LOG_HI)
    scaled = POWER*high*DEN/LOG_LO
    M = upward(scaled.numerator, scaled.denominator)
    l, d = bounded_dyadic(lower, True)
    u, e = bounded_dyadic(upper, False)
    assert m*LOG_HI*2*a*b + POWER*DEN*7*a*a <= 2*POWER*DEN*b*b
    assert POWER*DEN*b*b <= M*LOG_LO*a*b + 3*POWER*DEN*a*a
    # Avoid large powers of two by cancelling the shared binary exponent.
    assert l == 0 or (M <= POWER*d and l**POWER < 1 << (POWER*d-M))
    assert u > 0 and (m > POWER*e or 1 << (POWER*e-m) < u**POWER)
    return a, b, m, M, l, d, u, e


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ledger", type=Path, help="write the compact eight-integer fences")
    args = parser.parse_args()
    bounds, records, pairs = PLACEMENT["archived_bounds"]()
    rows = [fence(t, *limit) for t, limit in sorted(bounds.items())]
    if args.ledger:
        args.ledger.write_text("".join(" ".join(map(str, row))+"\n" for row in rows))
    print(f"{len(rows)} rational fences cover {records} brackets in {pairs} nonempty pairs.")
    print(f"Only powers of degree {POWER} of outward-rounded eight-bit significands are used.")


if __name__ == "__main__":
    main()
