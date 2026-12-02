"""Check the four-fifths seam constants at every lower size using rationals."""
from fractions import Fraction as Q
from math import isqrt

from check_rational import PI_LO, PI_HI


def audit():
    price = Q(39, 20)
    term = total = Q(1)
    for j in range(1, 7):
        term *= price / j
        total += term
    assert 7 < total
    jumps = []
    gaps = []
    before = None
    for n in range(251, 1000):
        h = isqrt(49*n) // 20
        assert 400*h*h <= 49*n < 400*(h+1)**2
        if before is not None and before != h:
            assert h == before + 1
            jumps.append((n, h))
        before = h

        a = h + Q(4, 5)
        theta_lo = a * PI_LO / n
        theta_hi = a * PI_HI / n
        assert 0 < theta_lo <= theta_hi < Q(2, 25)
        sin_lo = theta_lo - theta_hi**3/6
        assert 0 < sin_lo and 1 < n * sin_lo**2
        height_lo = PI_LO * (1 - theta_hi**2/2) / theta_hi
        assert 0 < height_lo and Q(144, 25)*n < height_lo**2
        assert theta_hi + Q(12, 25) < PI_LO/5

        # After the certified coefficient-ratio factor of at most seven,
        # the right endpoint of the actual last window precedes the sample.
        gap = n / (h + Q(1, 2)) - n / a
        assert price < gap
        gaps.append((gap, n, h))
    assert jumps == [(294, 6), (400, 7), (523, 8), (662, 9), (817, 10), (988, 11)]
    pairs = sum(1000 - max(251, 20*k) for k in range(8, 50))
    print("749 old sizes, all six rank increases checked:", jumps)
    print("Smallest exterior log-gap lower bound:", min(gaps))
    print("Size/cutoff pairs:", pairs)


if __name__ == "__main__":
    audit()
