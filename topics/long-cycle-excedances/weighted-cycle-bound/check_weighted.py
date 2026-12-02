"""Compare literal permutations with exact counting by the cycle of the least label."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, permutations
import json
from math import factorial
from pathlib import Path


def cycle_partitions(p):
    partitions = Counter()
    for sigma in permutations(range(p)):
        unseen = set(range(p))
        supports = []
        while unseen:
            point = min(unseen)
            mask = 0
            while point in unseen:
                unseen.remove(point)
                mask |= 1 << point
                point = sigma[point]
            supports.append(mask)
        partitions[tuple(supports)] += 1
    return partitions


def verify(p, weights, partitions):
    full = (1 << p) - 1
    mass = [sum(weights[i] for i in range(p) if mask >> i & 1)
            for mask in range(1 << p)]
    minima = Counter()
    for parts, multiplicity in partitions.items():
        minima[min(mass[mask] for mask in parts)] += multiplicity
    for k in range(1, sum(weights) + 2):
        @cache
        def count(mask):
            if not mask:
                return 1
            anchor = mask & -mask
            subtotal = 0
            cycle = mask
            while cycle:
                if cycle & anchor and mass[cycle] >= k:
                    subtotal += factorial(cycle.bit_count() - 1) * count(mask ^ cycle)
                cycle = (cycle - 1) & mask
            return subtotal

        literal = sum(number for weight, number in minima.items() if weight >= k)
        assert literal == count(full)
        assert k * literal <= factorial(p - 1) * sum(min(w, k) for w in weights)
        if sum(weights) >= k:
            assert factorial(p - 1) * sum(min(w, k) for w in weights) <= 3 * k * literal
        if all(w in (0, k) for w in weights):
            assert literal == weights.count(k) * factorial(p - 1)
        yield dict(weights=weights, threshold=k, acceptable=literal)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", type=Path, help="write each compared count as JSON Lines")
    args = parser.parse_args()
    stream = args.cases.open("w") if args.cases else None
    try:
        for p in range(1, 8):
            checked = 0
            parts = cycle_partitions(p)
            for weights in combinations_with_replacement(range(4), p):
                for row in verify(p, weights, parts):
                    if stream:
                        print(json.dumps(row, separators=(",", ":")), file=stream)
                    checked += 1
            print(f"p={p} permutations={factorial(p)} cases={checked}")
    finally:
        if stream:
            stream.close()


if __name__ == "__main__":
    main()
