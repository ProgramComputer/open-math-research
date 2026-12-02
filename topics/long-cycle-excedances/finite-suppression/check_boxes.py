"""Reproduce the exact rectangular color-acceptance suppression certificate."""
import argparse
from fractions import Fraction
from functools import cache, lru_cache
from itertools import accumulate
import json
from math import isqrt
from pathlib import Path


@cache
def rough_probability(p, cutoff):
    if p == 0:
        return Fraction(1)
    return sum(
        (rough_probability(p - length, cutoff) for length in range(cutoff, p + 1)),
        Fraction(0),
    ) / p


@lru_cache(maxsize=512)
def binomial_cumulative_numerators(n, p, j):
    """Prefix sums of integer binomial masses, with denominator p^n."""
    term = (p - j) ** n
    terms = [term]
    for i in range(n):
        term, remainder = divmod(term * (n - i) * j, (i + 1) * (p - j))
        assert remainder == 0
        terms.append(term)
    cumulative = tuple(accumulate(terms))
    assert cumulative[-1] == p**n
    return cumulative


@cache
def endpoint_choices(n, p, k):
    assert 0 < k <= n
    miss = [Fraction(binomial_cumulative_numerators(n, p, j)[k - 1], p**n)
            for j in range(1, p)]
    # Choice 0 is a single cycle in the lower bound and a fixed-point exclusion
    # in the upper bound. Other choices use rough permutation probabilities.
    lower = Fraction(1, p)
    anchored_miss = Fraction(binomial_cumulative_numerators(n - 1, p, 1)[k - 2], p ** (n - 1))
    upper = 1 - anchored_miss / p
    lower_cutoff = upper_cutoff = 0
    for cutoff in range(1, p + 1):
        rough = rough_probability(p, cutoff)
        candidate_lower = rough - sum(miss[j - 1] / j for j in range(cutoff, p))
        candidate_upper = rough + sum((1 - miss[j - 1]) / j for j in range(1, cutoff))
        if candidate_lower > lower:
            lower, lower_cutoff = candidate_lower, cutoff
        if candidate_upper < upper:
            upper, upper_cutoff = candidate_upper, cutoff
    return lower, upper, lower_cutoff, upper_cutoff


@cache
def transform_error(n, p):
    return 2 * n * Fraction(p - 1, p) ** n


@cache
def exp_lower(n, q):
    x = Fraction(n, q * q)
    term = total = Fraction(1)
    for j in range(1, 21):
        term *= x / j
        total += term
    return total


def box_budget(h, n0, n1, k0, k1):
    lo, hi, lower_choices, upper_choices = [], [], [], []
    for p in (h, h + 1):
        lower, _, lo_cutoff, _ = endpoint_choices(n0, p, k1)
        _, upper, _, hi_cutoff = endpoint_choices(n1, p, k0)
        lo.append(lower - transform_error(n0, p))
        hi.append(upper)
        lower_choices.append(lo_cutoff)
        upper_choices.append(hi_cutoff)
    assert min(lo) > 0
    ratio = 150 * max(hi[0] / lo[1], hi[1] / lo[0]) / exp_lower(n0, h + 1)
    return ratio, lower_choices, upper_choices


def ceil_scaled(x, scale):
    return (x.numerator * scale + x.denominator - 1) // x.denominator


def certificate():
    boxes = []
    fallback_rows = []
    skipped = 0
    worst = (Fraction(0), None)
    all_boxes = set()
    for h in range(1, 12):
        q = h + 1
        first = max(251, (400 * h * h + 48) // 49)
        fallback = next(n for n in range(first, 1000) if exp_lower(n, q) > Fraction(750 * q, h))
        fallback_rows.append([h, first, fallback])
        skipped += sum(n // 2 - 7 for n in range(fallback, 1000))
        if fallback == first:
            continue
        pending = [(first, fallback - 1, 8, (fallback - 1) // 2)]
        while pending:
            n0, n1, k0, k1 = pending.pop()
            if k0 > n1 // 2:
                continue
            k1 = min(k1, n1 // 2)
            assert k1 <= n0
            ratio, lo, hi = box_budget(h, n0, n1, k0, k1)
            if ratio < 1:
                bounds = [h, n0, n1, k0, k1]
                boxes.append([*bounds, *lo, *hi])
                worst = max(worst, (ratio, bounds))
                for n in range(n0, n1 + 1):
                    for k in range(k0, min(k1, n // 2) + 1):
                        assert (n, k, h) not in all_boxes
                        all_boxes.add((n, k, h))
                continue
            assert n0 != n1 or k0 != k1, (h, n0, k0)
            if n1 - n0 >= k1 - k0:
                mid = (n0 + n1) // 2
                pending.extend(((n0, mid, k0, k1), (mid + 1, n1, k0, k1)))
            else:
                mid = (k0 + k1) // 2
                pending.extend(((n0, n1, k0, mid), (n0, n1, mid + 1, k1)))
    covered = sum((n // 2 - 7) * (isqrt(49 * n) // 20) for n in range(251, 1000))
    assert len(all_boxes) + skipped == covered
    return {
        "fallback_rows": fallback_rows,
        "boxes": sorted(boxes),
        "boxed_triples": len(all_boxes),
        "fallback_triples": skipped,
        "eligible_triples": covered,
        "worst_box": worst[1],
        "worst_box_upper_billionths": ceil_scaled(worst[0], 10**9),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=Path)
    options = parser.parse_args()
    data = certificate()
    if options.write is not None:
        options.write.write_text(json.dumps(data, indent=2) + "\n")
    else:
        saved = Path(__file__).with_name("suppression-boxes.json")
        assert data == json.loads(saved.read_text())
    print(f"{len(data['boxes'])} endpoint boxes; {data['boxed_triples']} boxed triples; "
          f"{data['fallback_triples']} fallback triples; "
          f"worst strict upper {data['worst_box_upper_billionths']}/10^9")


if __name__ == "__main__":
    main()
