"""Use two exact parametrizations to check every shift in five fixed families."""
from collections import defaultdict
from itertools import combinations, product
from math import isqrt
import json


def verify(p, a, S):
    assert p > 3 and all(p % d for d in range(2, isqrt(p)+1))
    m = len(S)
    assert len(set(S)) == m and 24 <= m and m*m <= p
    f = [(x**3 + a*x) % p for x in range(p)]
    sqrt = [[] for _ in range(p)]
    for y in range(p):
        sqrt[y*y % p].append(y)

    # Slope-first enumeration. K = slope * (y+v) pins the sum of ordinates.
    reconstructed = [set() for _ in range(p)]
    for x, u in combinations(S, 2):
        k = (x*x + x*u + u*u + a) % p
        if k == 0:
            # Equal cubic values also permit the horizontal line through y=v.
            for y in range(p):
                reconstructed[(y*y-f[x]) % p].add(((-x-u) % p, -y % p))
        for slope in range(1, p):
            y = (k * pow(slope, -1, p) - slope*(u-x)) * ((p+1)//2) % p
            b = (y*y-f[x]) % p
            z = (slope*slope-x-u) % p
            reconstructed[b].add((z, (slope*(x-z)-y) % p))

    # Direct enumeration from the two input equations. Track all signs.
    collisions = defaultdict(list)
    counts = []
    for b in range(p):
        targets = set()
        at = defaultdict(dict)
        for x, u in combinations(S, 2):
            inv = pow(u-x, -1, p)
            for y, v in product(sqrt[(f[x]+b) % p], sqrt[(f[u]+b) % p]):
                slope = (v-y)*inv % p
                z = (slope*slope-x-u) % p
                w = (slope*(x-z)-y) % p
                assert (w*w-f[z]-b) % p == 0
                targets.add((z, w))
                if f[x] != f[u]:
                    at[z].setdefault((x, u), (y, v))
        assert targets == reconstructed[b]
        counts.append(len(targets))
        for z, pairs in at.items():
            for t, r in combinations(pairs, 2):
                collisions[t, r].append([b, z, *pairs[t], *pairs[r]])

    # Test both coordinates of the collision bound. Also test every threshold
    # at which the exceptional count increases, including its last jump.
    assert all(len({v[0] for v in rows}) <= len({v[1] for v in rows}) <= 3
               for rows in collisions.values())
    for n, threshold in enumerate(sorted(counts), 1):
        assert m*m*n <= (12*m + 5120*threshold)*p
    answer = dict(p=p, A=a, S=S, targets_by_b=counts,
                  colliding_pair_pairs=len(collisions))
    for (t, r), rows in collisions.items():
        if (set(t).isdisjoint(r) and len({v[0] for v in rows}) == 3
                and all((4*a**3 + 27*v[0]**2) % p for v in rows)):
            answer["three_shifts"] = dict(pairs=[t, r], b_z_y1_v1_y2_v2=rows)
            break
    return answer


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    special = [x for x in range(577) if x**3 % 577 in {1, 3, 8, 9, 11, 14, 19, 20}]
    cases = [verify(577, a, list(range(1, 25))) for a in (0, 1, 576)]
    cases.append(verify(577, 0, special))
    assert cases[-1]["targets_by_b"][218] == 0
    assert all(pow((x**3+218) % 577, 288, 577) == 576 for x in special)
    cases.append(verify(1009, 2, [x*x for x in range(31)]))
    assert "three_shifts" in cases[0]
    print(json.dumps(cases, separators=(",", ":")))


if __name__ == "__main__":
    main()
