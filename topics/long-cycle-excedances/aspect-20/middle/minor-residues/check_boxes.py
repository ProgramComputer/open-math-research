"""Rational height/cutoff boxes for the intermediate wide minor-pole envelope."""
import argparse
from functools import cache
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

P, U = Q(157, 50), Q(22, 7)


def expm1_lower(z: Q) -> Q:
    term = total = z
    for j in range(2, 11):
        term *= z / j
        total += term
    return total


@cache
def envelope(k_lo: int, k_hi: int, lo: int, hi: int, aspect: int = 20, size_floor: int = 251) -> tuple[Q | None, int]:
    shift = Q(6, k_lo) + Q(9, k_lo**2)
    support = shift * (1 + (hi / P)**2)
    if support < 8:
        return None, 0
    density = Q(1, lo) + Q(2, 5 * isqrt(k_lo - 1))
    tail_exponent = Q(lo, 2) - Q(7, 10) * (k_hi - 1)
    if tail_exponent > 0:
        density = min(density, 1 / expm1_lower(tail_exponent))
    n_lower = max(size_floor, aspect * k_lo, 1 + (lo / U)**2)
    sigma = P**2 / (P**2 + hi**2)
    best = None
    count = 0
    for p in range(3, 95, 2):
        if p * p - 1 > support:
            break
        count += 1
        u = (p * p - 1) * sigma
        b = min((p * U / lo)**2, (1 + shift) * (1 + (U / lo)**2) - 1)
        radial = -n_lower * u / (2 + u)
        tilt = U * (p - 1) * density * (1 + b)**(k_hi // 2)
        value = (radial + tilt) * Q(2, p - 1)
        best = value if best is None else max(best, value)
    return best, count


def tree(k_lo: int, k_hi: int, lo: int, hi: int, aspect: int = 20, decay: int = 3, size_floor: int = 251):
    value, _ = envelope(k_lo, k_hi, lo, hi, aspect, size_floor)
    if value is None or value < -decay:
        return None
    if k_lo < k_hi and (k_hi - k_lo >= 2 * (hi - lo) or hi - lo == 1):
        cut = (k_lo + k_hi) // 2
        return ('k', cut, tree(k_lo, cut, lo, hi, aspect, decay, size_floor), tree(cut + 1, k_hi, lo, hi, aspect, decay, size_floor))
    assert lo + 1 < hi, (k_lo, k_hi, lo, hi)
    cut = (lo + hi) // 2
    return ('s', cut, tree(k_lo, k_hi, lo, cut, aspect, decay, size_floor), tree(k_lo, k_hi, cut, hi, aspect, decay, size_floor))


def leaves(t, k_lo, k_hi, lo, hi):
    if t is None:
        yield (k_lo, k_hi, lo, hi)
    else:
        kind, cut, left, right = t
        if kind == 'k':
            assert k_lo <= cut < k_hi
            yield from leaves(left, k_lo, cut, lo, hi)
            yield from leaves(right, cut + 1, k_hi, lo, hi)
        else:
            assert lo < cut < hi
            yield from leaves(left, k_lo, k_hi, lo, cut)
            yield from leaves(right, k_lo, k_hi, cut, hi)


def lean_tree(t, depth=0):
    if t is None:
        return '.leaf'
    kind, cut, left, right = t
    if left is None and right is None:
        return f'(.split{kind.upper()} {cut} .leaf .leaf)'
    a, b = (lean_tree(sub, depth + 1) for sub in (left, right))
    return f'(.split{kind.upper()} {cut}\n{"  " * (depth + 1)}{a}\n{"  " * (depth + 1)}{b})'


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--lean-tree', type=Path)
    cli.add_argument('--aspect18', action='store_true', help='check the wider 50–454 cutoff slab')
    options = cli.parse_args()
    assert Q(57, 64) * (1 + (5 / P)**2) < 8
    assert U**2 * 9998 < 315**2
    assert 1 + Q(57, 64) * (1 + (315 / P)**2) < 95**2
    root = (50, 454, 5, 315) if options.aspect18 else (8, 499, 5, 315)
    aspect, decay = (18, 2) if options.aspect18 else (20, 3)
    size_floor = 1000 if options.aspect18 else 251
    answer = tree(*root, aspect, decay, size_floor)
    exhausted = 0
    boxes = 0
    terms = 0
    top = None
    for box in leaves(answer, *root):
        value, count = envelope(*box, aspect, size_floor)
        if value is None:
            exhausted += 1
        else:
            assert value < -decay, box
            top = (value, box) if top is None else max(top, (value, box))
            boxes += 1
            terms += count
    assert top is not None
    ceiling = -(-top[0].numerator * 10**6 // top[0].denominator)
    print(f'{boxes} nonempty boxes, {exhausted} empty boxes, {terms} pole inequalities')
    print(f'Worst log ratio per j ≤ {ceiling}/10^6 at {top[1]}')
    rendered = lean_tree(answer)
    if options.lean_tree:
        options.lean_tree.write_text(rendered + '\n')
    else:
        if options.aspect18:
            source = (Path(__file__).resolve().parents[3] / "aspect-18" / "Aspect18MinorArithmetic.lean").read_text()
        else:
            source = Path(__file__).with_name("IntermediateMinorArithmetic.lean").read_text()
        table = source.split("private def certificate : BoxTree :=\n", 1)[1].split("\n\n", 1)[0]
        assert table == "\n".join("  " + line for line in rendered.splitlines())
