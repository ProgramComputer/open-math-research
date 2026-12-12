from itertools import combinations
from columns import orbitcols
from collections import defaultdict


def degrees(mask):
    return [
        sum(
            bool(mask & (1 << j))
            for j, e in enumerate(combinations(range(4), 2))
            if x in e
        )
        for x in range(4)
    ]


def masks(base):
    return sorted([int(p.name[1:]) for p in base.glob("m[0-9]*")])


def choose_columns(base, output):
    cs = orbitcols()
    seen = defaultdict(set)
    for m in masks(base):
        deg = degrees(m)
        with (base / f"m{m}/nodes.tsv").open() as f:
            for ln in f:
                fields = ln.split()
                if fields[4] not in "LS":
                    continue
                for s, k in zip(deg, map(int, fields[6:10])):
                    if k < 2016:
                        seen[s].add(k)
    print("Used columns", [(s, len(ks)) for s, ks in seen.items()])
    for s, ks in seen.items():
        (output / f"states-{s}.tsv").write_text(
            "".join(f"{k} {cs[k]}\n" for k in sorted(ks))
        )
