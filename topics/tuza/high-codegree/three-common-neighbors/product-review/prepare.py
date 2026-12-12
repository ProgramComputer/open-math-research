"""Validate every seven-vertex literal and build the role/constant table for all decisions."""

from itertools import combinations
from pathlib import Path


def require(v, m):
    if not v:
        raise ValueError(m)


def tables(scratch, outside, full=False):
    core = [p for p in combinations(range(7), 2) if p[0] < 3]
    slot = {e: 1 << j for j, e in enumerate(core)}
    triangles = [
        sum(slot[e] for e in combinations(t, 2))
        for t in combinations(range(7), 3)
        if all(e in slot for e in combinations(t, 2))
    ]
    packings = {0}
    for t in triangles:
        packings |= {p | t for p in packings if not p & t}
    rules = []
    ordinary = []
    for line in (scratch / "basis.tsv").read_text().splitlines():
        d, x, p, *keys = map(int, line.split())
        if x < 0 or p < 0:
            require(
                x == p == -1 and len(keys) == 3 and len(set(keys)) == 1 and 256 <= keys[0] <= 260,
                "invalid resource",
            )
            require(d == (9 if keys[0] < 260 else 3), "unexpected historical cap")
            rules.append((((9 if full else 8) if keys[0] < 260 else 3), *keys))
            continue
        require(
            0 <= x < 1 << 15 and p in packings and (p or x), "invalid packing literal"
        )
        bad = 0
        for t in triangles:
            if not t & x:
                bad |= t
        require(
            not bad & p and d == x.bit_count() - 2 * (p.bit_count() // 3),
            "core budget or uncovered packed edge",
        )
        check = []
        for c in range(3):

            def mask(s):
                return sum(bool(slot[c, 3 + a] & s) << a for a in range(4))

            check.append(16 * mask(bad | p) + mask(x))
        require(keys == check, "wrong boundary")
        rules.append((d, *keys))
        ordinary.append((d, keys))
    if full:
        rules.extend((8, k, k, k) for k in range(2309, 2315))
        rules.extend((1, k, k, k) for k in (2315, 2316))
    for d, keys in ordinary:
        for t in range(4):
            for j in range(3):
                rules.append(
                    (
                        d + outside,
                        *(
                            261 + 512 * t + 256 * (c == j) + q
                            for c, q in enumerate(keys)
                        ),
                    )
                )
    return rules


if __name__ == "__main__":
    import sys

    for row in tables(
        Path(sys.argv[1]), int(sys.argv[2]), len(sys.argv) > 3 and sys.argv[3] == "full"
    ):
        print(*row)
