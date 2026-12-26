"""Check the angular rectangle coverage and the counts in the compact log."""

from fractions import Fraction as F
from pathlib import Path
import re
import sys

BASE = Path(__file__).resolve().parent
SOURCE = (BASE / "compact.cpp").read_text()
LANES = int(re.search(r"constexpr int L=(\d+);", (BASE / "state.hpp").read_text())[1])


def grids(name, start, width):
    body = re.search(r"vector<Box> " + name + r"=(.*);", SOURCE)[1]
    intervals = []
    cursor = start
    for spec in re.findall(r"\{([^{}]+)\}", body):
        x, dx, k = map(F, spec.split(","))
        assert k.denominator == 1 and k > 0 and 0 < dx <= width
        assert all(q.denominator & (q.denominator-1) == 0 for q in (x, dx))
        assert x <= cursor < x + dx*k
        cursor = x + dx*k
        assert x - 10*dx/4 >= F(3, 5) and cursor + 11*dx/4 <= 180
        intervals.append([x+dx*i for i in range(int(k)+1)])
    assert cursor >= 173
    return intervals


def count(cols, rows):
    boxes = points = 0
    for b in grids(cols, F(5, 4), F(9, 8)):
        for a in grids(rows, F(3), F(2)):
            if b[0] >= a[-1]:
                continue
            boxes += 1
            db, da = b[1]-b[0], a[1]-a[0]
            kept = set()
            for i, u in enumerate(b):
                for j in range(0, len(a), LANES):
                    if a[j] + LANES*da < u-db:
                        continue
                    points += LANES
                    for r in range(j, min(j+LANES, len(a))):
                        if a[r]+da >= u-db:
                            kept.add((i,r))
            for i in range(1, len(b)):
                for j in range(1, len(a)):
                    if b[i-1] < a[j]:
                        assert all((s,t) in kept
                                   for s in (i-1,i) for t in (j-1,j))
    return boxes, points


def verify(log):
    small = count("cols", "rows")
    wide = count("wideX", "wideY")
    print("Checked rectangle and padded point counts", small, wide)
    if log is None:
        return
    lines = iter(log.read_text().splitlines())
    boxes = terms = 0
    previous = F(1)
    for m in range(129, 4096):
        b, p = small if m < 512 else wide
        boxes += b
        terms += m*p
        if m % 32 != 31:
            continue
        line = next(lines)
        match = re.fullmatch(
            r"m=(\d+) boxes=(\d+) terms=(\d+) margin=([0-9.]+) at (\d+) ([0-9.]+) ([0-9.]+)", line)
        assert match and tuple(map(int, match.groups()[:3])) == (m, boxes, terms)
        margin = F(match[4])
        assert F(2, 1000) <= margin <= previous
        assert 129 <= int(match[5]) <= m
        previous = margin
    match = re.fullmatch(
        r"orders 129 4095 step 1 minimum ([0-9.]+) at m=(\d+) x=([0-9.]+) y=([0-9.]+)", next(lines))
    assert match and abs(previous - F(match[1])) <= F(1, 10**9)
    assert re.search(rf" terms {terms} rate ", next(lines))
    assert not list(lines)
    print(f"PASS 3967 orders, {boxes} boxes, {terms} padded inner indices")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
