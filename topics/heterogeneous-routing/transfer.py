"""Rational interval check of Huang (2013), Appendix A.2.

The third link has total c. Arc two has total b, whose square is b2(c).
Throughout each interval b2 is increasing since 143*c > 110*s.
The residual is the largest user's total allocation minus its demand.
Only the diagnostics use floats. The assertions operate on rationals.
"""
from fractions import Fraction as Q
from math import isqrt



def calc(s, cl, ch, bot, top):

    def b2(c):
        return (13 * c ** 11 - 11 * s * c ** 10 - 1000) / 4

    def b(c):
        w = b2(c)
        v = 10 ** 14
        lo = isqrt(w.numerator * v ** 2 // w.denominator)
        assert Q(lo, v) ** 2 <= w < Q(lo + 1, v) ** 2
        return (Q(lo, v), Q(lo + 1, v))

    def check(lo, hi):
        """Enclose the residual and social cost throughout [lo, hi]."""
        bl = b(lo)[0]
        bh = b(hi)[1]
        al = 221 - bh - hi
        ah = 221 - bl - lo
        ml = 40 * al + 5000
        mh = 40 * ah + 5000
        p1l = 20 * al + 5000
        p1h = 20 * ah + 5000
        p2l = bl * bl + 500
        p2h = bh * bh + 500
        p3l = lo ** 11
        p3h = hi ** 11
        nl = 4 * bl * bl + 1000 - mh
        nh = 4 * bh * bh + 1000 - ml
        assert min(al, bl, lo) > 0 and min(ml, nl) > max(p2h, p3h)
        assert nh < p1l and p3h + 11 * s * hi ** 10 < min(p1l, p2l)
        xl = al + (ml - p2h) / (2 * bh) + (ml - p3h) / (11 * hi ** 10) - 200
        xh = ah + (mh - p2l) / (2 * bl) + (mh - p3l) / (11 * lo ** 10) - 200
        L = al * p1l + bl * p2l + lo * p3l
        H = ah * p1h + bh * p2h + hi * p3h
        return (xl, xh, L, H)
    print('ends', float(check(cl, cl)[0]), float(check(ch, ch)[1]))
    assert check(cl, cl)[0] > 0 > check(ch, ch)[1]
    _, _, L, H = check(cl, ch)
    print('cost', float(L), float(H))
    assert L > bot and H < top


calc(Q(1, 10), Q('1.944778864'), Q('1.944778867'), 1558626, 1558628)
calc(Q(0), Q('1.937036653'), Q('1.937036656'), 1558632, 1558635)
