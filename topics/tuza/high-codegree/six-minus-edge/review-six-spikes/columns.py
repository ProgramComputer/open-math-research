"""Generate all spike-permutation orbits, or just those used by a product proof."""

from itertools import permutations
from pathlib import Path
import sys


def change(v, p):
    return v & 3 | sum(((v >> (2 + i)) & 1) << (2 + p[i]) for i in range(3))


def orbitcols():
    s = set()
    maps = [[change(x, p) for x in range(32)] for p in permutations(range(3))]
    for occ in range(32):
        for ban in range(32):
            if occ & ban != occ:
                continue
            for paid in range(32):
                s.add(min((m[occ] << 10) | (m[ban] << 5) | m[paid] for m in maps))
    return sorted(s)


if __name__ == "__main__":
    wanted = {
        int(i)
        for line in Path(sys.argv[1]).read_text().splitlines()
        if (rec := line.split())[4] in ("S", "L")
        for i in rec[6:]
    }
    cols = orbitcols()
    assert len(cols) == 2016
    for i in sorted(wanted & set(range(2016))):
        print(i, cols[i])
