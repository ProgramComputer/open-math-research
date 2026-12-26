"""Exact arithmetic audit of the redirected cut and its two extensions.

Run with Python 3.10 or later and assertions enabled. Only the standard
library is used. Geometric assumptions are checked in the written review.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb


def bits(n):
    return product(range(2), repeat=n)


def subsets(items):
    return (frozenset(x for x, keep in zip(items, mask) if keep)
            for mask in bits(len(items)))


def unit_covers():
    # Orient a packed face as 012 and, in K5, a second face as 034.
    count = 0
    for n in (4, 5):
        edges = set(combinations(range(n), 2))
        triangles = [set(combinations(vs, 2)) for vs in combinations(range(n), 3)]
        packed = [triangles[0]]
        if n == 5:
            packed.append(set(combinations([0, 3, 4], 2)))
        covers = [c for c in subsets(sorted(edges)) if all(c & t for t in triangles)]
        for requests in subsets(sorted(set.union(*packed))):
            budget = 2*len(packed) + sum(len(t & requests) >= 2 for t in packed)
            required = [requests]
            if n == 4 and len(requests) <= 2:
                for spoke in requests:
                    label = tuple(sorted(set(range(n)) - set(spoke)))
                    required.append(requests | {label})
            for need in required:
                assert any(need <= c and len(c) <= budget for c in covers)
                count += 1
    print("Unit cover tests", count)


def face_tests():
    # A 0 denotes no slot, a 1 an ordinary one, and a 2 a preferred one.
    count = 0
    for modes in product(range(3), repeat=3):
        pref = {i for i, mode in enumerate(modes) if mode == 2}
        allocation = F(modes.count(1)*5, 96) + F(len(pref), 6)
        for y in bits(3):
            events = Counter()
            for private in bits(6):
                req = frozenset(i for i, mode in enumerate(modes)
                                if mode and y[i] != private[2*i]
                                and (mode == 2 or y[i] != private[2*i+1]))
                events[req] += 1
            # Compare the full joint distribution with the three marginals.
            for req in subsets(range(3)):
                ways = 1
                for i, mode in enumerate(modes):
                    ways *= mode if i in req else 4-mode
                assert events[req] == ways
            charge = F(sum(w for req, w in events.items() if len(req) >= 2), 64)
            assert charge <= allocation
            if 0 in modes:
                assert allocation-charge >= len(pref)*F(3, 128)
            for i in pref:
                once = sum(w for req, w in events.items() if i in req and len(req) == 2)
                if 0 not in modes:
                    assert F(once, 32) >= F(3, 8)
                probability = sum(F(w, 32*len(req & pref)) for req, w in events.items()
                                  if i in req and len(req) <= 2)
                assert probability >= F(1, 2)
            # Lexicographic priorities suffice by relabeling the slots.
            for req in events:
                for canceled in subsets(sorted(req & pref)):
                    left = req - canceled
                    if len(req) <= 2 and req & pref:
                        selected = min(req & pref)
                        assert selected in canceled or selected == min(left & pref)
                    credit = F(len(canceled), 2) if len(req) == 2 else 0
                    assert credit <= int(len(req) >= 2) - int(len(left) >= 2)
            count += 1
    print("Conditional face distributions", count)


def parity_tests():
    # After conditioning on both requests, use 0,1 for face bits, 2..5
    # for outside bits. A flipped comparison uses two outside bits.
    forms = [(i, j, False) for i in (0, 1) for j in range(2, 6)]
    forms += [(i, j, True) for i, j in combinations(range(2, 6), 2)]
    vectors = [[v[i] ^ v[j] ^ flip for v in bits(6)] for i, j, flip in forms]
    assert all(sum(v) == 32 for v in vectors)
    for a, b in product(vectors, repeat=2):
        assert sum(x*y for x, y in zip(a, b)) >= 16
    print("Cross-unit comparison pairs", len(forms)**2)


def star_tests():
    # Each extra edge ends at a separate leaf, with either endpoint
    # of the preferred edge as its parent. Fix one bit by symmetry.
    count = 0
    for d in range(4):
        for sides in bits(d):
            for fixed in (0, 1):
                omission = cancellation = 0
                for b, x, *leaves in bits(d+2):
                    partners = all(v == (fixed, b)[s] for s, v in zip(sides, leaves))
                    if partners and fixed != b:
                        omission += x == b
                        cancellation += x == fixed
                assert omission == cancellation == 1
                count += 1
    margins = []
    for d in (1, 2):
        p = F(1, 2**(d+2))
        margins.append(p + p*F(3, 8)/2 + F(7*d, 96) - F(7, 32))
    assert margins == [F(1, 384), F(1, 768)]
    print("Conditional stars", count, "isolated margins", *margins)


def omission_table():
    # Enumerate every connected h-edge graph padded to h+1 vertices,
    # together with any other simple graphs on these vertices. Products
    # over components account for all larger vertex counts.
    worst = [F(1)]
    for h in range(1, 6):
        n = h+1
        rows = list(bits(n))
        q = 0
        for edges in combinations(combinations(range(n), 2), h):
            total = sum(2**sum(v[a] == v[b] for a, b in edges) for v in rows)
            q = max(q, total)
        worst.append(max([F(q, 2**(n+h))] + [worst[t]*worst[h-t] for t in range(1, h)]))
    result = [1-v for v in worst]
    assert result == [0, F(1, 4), F(7, 16), F(9, 16), F(43, 64), F(95, 128)]
    print("Minimum omissions", *result[1:])
    return result


def duplicate_target(h, improved=False):
    # Sum over request counts, discarding selections that cannot save.
    saving = F(0)
    for size in range(h+1):
        conditional = max(0, F(size, 2)-1)
        if size == 2:
            conditional = F(1, 4) if improved else F(1, 8)
        saving += comb(h, size)*conditional
    return F(7*h, 32)-saving/2**h


def block_tests(m):
    targets = [duplicate_target(h) for h in range(1, 9)]
    assert targets == [F(7, 32), F(13, 32), F(35, 64), F(41, 64),
                       F(89, 128), F(369, 512), F(743, 1024), F(367, 512)]
    assert all(t <= m[min(h, 5)] for h, t in enumerate(targets, 1))
    upper = max(targets[5:] + [1-F(9, 32)])
    assert upper == F(743, 1024) <= F(70, 96)
    print("Targets before improved double selection", *targets)
    results = []
    for h in range(2, 7):
        target = duplicate_target(h, h == 2) if h < 6 else upper
        n = min(h, 4)
        margins = []
        for j in range(1, 10):
            if h == 6 and j == 1:
                omission = m[5]
            else:
                # Test every sorted tuple up to the sum cap, including
                # unbalanced ones and tuples below the cap.
                values = []
                for ds in combinations_with_replacement(range(j+1), n):
                    if h*sum(ds) > n*j:
                        continue
                    ps = [F(1, 2**(2+d)) for d in ds]
                    value = sum(p*(1-sum(ps[:i])) for i, p in enumerate(ps))
                    values.append(value)
                omission = min(values)
            margins.append((omission+F(7*j, 96)-target, j))
        results.append(min(margins))
    assert results == [(F(1, 192), 2), (0, 3), (F(5, 192), 1),
                       (F(1, 384), 1), (F(43, 3072), 2)]
    for h, (margin, j) in enumerate(results, 2):
        print("Block", h, "minimum margin", margin, "at", j)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks")
    unit_covers()
    face_tests()
    parity_tests()
    star_tests()
    block_tests(omission_table())
    print("PASS")
