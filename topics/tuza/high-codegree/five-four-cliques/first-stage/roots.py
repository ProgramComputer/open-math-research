"""Derive the family and private-wing codes from both labelled endpoint stars."""

import argparse
import json
import sys
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
from types import SimpleNamespace

MASKS = {
    83: (0, 0),
    84: (0, 1),
    85: (0, 3),
    86: (1, 1),
    87: (1, 2),
    88: (1, 3),
    89: (1, 6),
}
PAIRS = tuple(combinations(range(4), 2))


def require(value, reason):
    if not value:
        raise ValueError(reason)


@cache
def canon(rows, internal):
    def code(p):
        return sum(rows[j] << (5 * i) for i, j in enumerate(p)) | sum(
            (1 << (20 + h))
            for h, (i, j) in enumerate(PAIRS)
            if tuple(sorted((p[i], p[j]))) in internal
        )

    return min(map(code, permutations(range(4))))


def vertices(m):
    return tuple(i for i in range(17) if m >> i & 1)


def arm(g, c, z, D, other, parent):
    private = vertices(g[c] & ~sum(1 << j for j in (0, 1, z, *D, other, parent)))
    require(len(private) == 4, "endpoint wing size")
    rows = tuple(
        sum((g[v] >> a & 1) << i for i, a in enumerate((*D, other, parent)))
        for v in private
    )
    internal = tuple((i, j) for i, j in PAIRS if g[private[i]] >> private[j] & 1)
    return (
        sum((g[parent] >> a & 1) << i for i, a in enumerate(D)),
        g[parent] >> other & 1,
        canon(rows, internal),
    )


def prepare(args):
    path = args.high / "tight-page-expansion"
    sys.path.insert(0, str(path / "two-paths/review"))
    from verify import hard_pairs
    from geometry import decode_type, observed

    keys = {
        decode_type(s): i
        for i, s in enumerate(json.loads((path / "review/signatures.json").read_text()))
    }
    domain = hard_pairs(
        SimpleNamespace(
            survivors=args.survivors,
            four=args.high / "four-clique-diamonds/certificates/tight-exclusions.json",
            literals=path / "two-paths/data/reductions.jsonl.gz",
        )
    )
    output = []
    for i, g in domain:
        pages = g[0] & g[1]
        saturated = [
            z
            for z in vertices(pages)
            if (g[0] & g[z]).bit_count() == (g[1] & g[z]).bit_count() == 5
        ]
        triple_part = {z for z in vertices(pages) if (g[z] & pages).bit_count() == 2}
        require(len(triple_part) == 3, "tight common-neighbor parts")
        roles = []
        for z in vertices(pages):
            k = keys[observed(g, g[z], 0, 1)]
            if k not in MASKS:
                continue
            D = g[z] & pages
            require(
                D.bit_count() == 3 and z in saturated,
                "three common vertices and saturated page",
            )
            p, q = (vertices(g[z] & g[c] & ~(pages | 3)) for c in (0, 1))
            (other,) = vertices(pages & ~(D | 1 << z))
            require(len(p) == len(q) == 1, "one private neighbor per endpoint")
            options = []
            for order in permutations(vertices(D)):
                A = arm(g, 0, z, order, other, p[0])
                B = arm(g, 1, z, order, other, q[0])
                for (a, o, x), (b, h, y) in ((A, B), (B, A)):
                    if (a, b) == MASKS[k]:
                        options.append((o + 2 * h, x, y))
            require(options, "no orientation for the advertised signature")
            roles.append([k, z, *min(options)])
        output.append([i, len(triple_part.intersection(saturated)), roles])
    args.output.write_text(json.dumps(output, separators=(",", ":")))
    print(
        "input",
        len(domain),
        "roots",
        dict(sorted(Counter(r[0] for _, _, roles in output for r in roles).items())),
        flush=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--high", type=Path, required=True)
    p.add_argument("--survivors", type=Path, required=True)
    p.add_argument("output", type=Path)
    prepare(p.parse_args())
