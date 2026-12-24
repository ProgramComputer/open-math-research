"""Exact Fourier check for the cone example. Standard library, Python 3.10+."""
from pathlib import Path

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
n = 1 << 13
steps = list(map(int, Path(__file__).with_name("steps.txt").read_text().split()))
S = set(steps)
assert len(steps) == len(S) == 312 and all(0 < t < n for t in S)
assert all((t ^ u) not in S for t in S for u in S)
chars = [sum(1 - 2*((z & t).bit_count() % 2) for t in S) for z in range(n)]
assert chars[0] == len(S) and min(chars) == -100
assert sum(x*x for x in chars) == n * len(S)
print(n, "vertices,", len(S), "neighbors, smallest eigenvalue", min(chars))
print("PASS")
