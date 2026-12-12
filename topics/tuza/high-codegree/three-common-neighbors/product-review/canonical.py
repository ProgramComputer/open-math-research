"""Normalize residual products directly from each raw code, without an orbit map."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import sys

P = tuple(permutations(range(4)))
Q = tuple(permutations(range(5)))
edges = tuple(combinations(range(5), 2))


def canonical(h):
    lines = [
        list(map(int, l.split()))
        for l in (h / "gap-domains.tsv").read_text().splitlines()
    ]
    if not lines or len(lines) % 3:
        raise ValueError("gap dimensions")

    @cache
    def images(code):
        masks = tuple(code >> (4 * i) & 15 for i in range(5))
        free = {e for i, e in enumerate(edges) if code >> (20 + i) & 1}
        ans = []
        for t in P:
            transformed = [sum((m >> i & 1) << t[i] for i in range(4)) for m in masks]
            ordered = tuple(sorted(transformed))
            head = sum(m << (4 * j) for j, m in enumerate(ordered))
            val = min(
                sum(
                    1 << (20 + i)
                    for i, (a, b) in enumerate(edges)
                    if tuple(sorted((s[a], s[b]))) in free
                )
                for s in Q
                if tuple(transformed[j] for j in s) == ordered
            )
            ans.append(head | val)
        return tuple(ans)

    out = Counter()
    for i in range(0, len(lines), 3):
        wings = []
        for a in range(3):
            n, *codes = lines[i + a]
            if len(codes) != n or len(set(codes)) != n:
                raise ValueError("invalid gap domain")
            wings.append(Counter(images(c) for c in codes))
        for A, B, C in product(*(g.items() for g in wings)):
            out[min(tuple(sorted(cds)) for cds in zip(A[0], B[0], C[0]))] += (
                A[1] * B[1] * C[1]
            )
    expect = {}
    for line in (h / "canonical.tsv").read_text().splitlines():
        row = tuple(map(int, line.split()))
        if len(row) != 4 or row[:3] in expect or row[3] <= 0:
            raise ValueError("invalid canonical row")
        expect[row[:3]] = row[3]
    if dict(out) != expect:
        raise ValueError("canonical counts mismatch")
    print(
        "Direct simultaneous tip permutations and independent private/center relabelings:",
        len(out),
        "canonical triples, weight",
        sum(out.values()),
    )


if __name__ == "__main__":
    canonical(Path(sys.argv[1]))
