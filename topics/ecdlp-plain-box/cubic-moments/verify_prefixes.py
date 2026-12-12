#!/usr/bin/env python3
"""Exhaustively check prefix moments and coefficient-orbit concentration."""

import argparse
from collections import Counter
from math import gcd, isqrt
from time import perf_counter


def primes_through(limit):
    for p in range(5, limit + 1, 2):
        if all(p % d for d in range(3, isqrt(p) + 1, 2)):
            yield p


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


def coefficient_classes(p):
    sixth_powers = {pow(a, 6, p) for a in range(1, p)}
    remaining = set(range(1, p))
    classes = []
    class_size = (p - 1) // gcd(p - 1, 6)
    while remaining:
        representative = min(remaining)
        orbit = {representative * power % p for power in sixth_powers}
        check(len(orbit) == class_size and orbit <= remaining,
              "sixth-power orbit", p, representative)
        classes.append((representative, orbit))
        remaining.difference_update(orbit)
    return classes


def verify_field(p, counters):
    cutoff = isqrt(p)
    # Count y directly, including y=0 once and both signs for other roots.
    roots = Counter(y * y % p for y in range(p))
    classes = coefficient_classes(p)
    found = [(u, v) for v in range(1, cutoff + 1) for u in range(1, v)
             if (v**3 - u**3) % p == 0]
    # Establish the predicted threshold from integral norm representations,
    # independently of the modular cube collision test above.
    expected = [(u, v) for v in range(1, cutoff + 1) for u in range(1, v)
                if u*u + u*v + v*v == p]
    check(len(expected) == int(p % 3 == 1) and found == expected,
          "critical collision", p, found, expected)
    last_exceptional = expected[0][1] if expected else cutoff + 1
    counts = [0] * p
    singular_character_sum = 0
    counters["primes"] += 1
    counters["nonzero coefficient classes"] += len(classes)
    for h in range(cutoff + 1):
        if h:
            cube = pow(h, 3, p)
            # W_b(h) is a running count of pairs satisfying the equation.
            for b in range(p):
                counts[b] += roots[(cube + b) % p]
            singular_character_sum += roots[h] - 1
            counters["coefficient-abscissa incidences"] += p
        deviations = [abs(count - h) for count in counts]
        moment = sum(dev * dev for dev in deviations[1:])
        check(deviations[0] == abs(singular_character_sum),
              "singular correction", p, h)
        predicted = p * (h + 2 * int(h >= last_exceptional)) - h*h
        check(moment + singular_character_sum**2 == predicted,
              "prefix moment", p, h, moment, predicted)
        counters["prefix moments"] += 1
        for representative, orbit in classes:
            distribution = Counter(deviations[b] for b in orbit)
            orbit_moment = sum(d*d * n for d, n in distribution.items())
            check(orbit_moment <= moment, "orbit moment", p, h, representative)
            # Checking positive attained deviations covers every real threshold:
            # between steps the exceptional count is constant and the bound weakens.
            tail = 0
            for deviation in sorted(distribution, reverse=True):
                if deviation == 0:
                    break
                tail += distribution[deviation]
                check(tail * deviation**2 <= moment,
                      "orbit tail", p, h, representative, deviation)
                check(tail * deviation**2 * (p - 1)
                      <= gcd(p - 1, 6) * predicted * len(orbit),
                      "normalized orbit tail", p, h, representative, deviation)
                counters["positive orbit tail thresholds"] += 1
            counters["orbit-prefix checks"] += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-prime", type=int, default=997)
    args = parser.parse_args()
    start = perf_counter()
    counters = Counter()
    for p in primes_through(args.max_prime):
        verify_field(p, counters)
    print(f"Verified all primes 5 <= p <= {args.max_prime}.")
    for label, count in counters.items():
        print(f"{label}: {count:,}")
    print(f"elapsed seconds: {perf_counter() - start:.3f}")


if __name__ == "__main__":
    main()
