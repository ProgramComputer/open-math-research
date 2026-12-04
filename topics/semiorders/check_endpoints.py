"""Exact endpoint determinant check. Run with python-flint 0.9.0 or compatible."""
from functools import lru_cache
from flint import fmpz_poly as Z, fmpq_poly as Q

T = Z([0, 1])
ONE = Z([1])


def delete(h, i):
    return tuple(c - (c > i) for c in h[:i] + h[i+1:])


@lru_cache(None)
def first(h):
    """Entry i counts extensions starting with the ith label (zero based)."""
    if len(h) == 1:
        return (ONE,)
    groups = []
    for i in range(h.count(0)):
        tail = first(delete(h, i))
        groups.append(T * sum(tail[:i], Z()) + sum(tail[i:], Z()))
    return tuple(groups)


def W(h):
    return sum(first(h), Z()) if h else ONE


def connected(n):
    if n == 1:
        yield (0,)
        return
    for h in connected(n-1):
        for c in range(h[-1], n-1):
            yield h + (c,)


def variations(a):
    return sum(i != j for i, j in zip(a, a[1:]))


def positive(f):
    """Strip factors of -t then use Descartes or Sturm on the negative axis."""
    if not f:
        return False
    while not f[0]:
        f = -f.right_shift(1)
    if f[0] < 0:
        return False
    if all(c * (-1)**i >= 0 for i, c in enumerate(f)):
        return True
    a = Q(f)
    b = a.derivative()
    at_zero, at_minus_inf = [], []
    while a:
        if a[0]:
            at_zero.append(a[0] > 0)
        at_minus_inf.append(a.leading_coefficient() * (-1)**a.degree() > 0)
        a, b = (b, -(a % b)) if b else (b, b)
    return variations(at_zero) == variations(at_minus_inf)


if __name__ == '__main__':
    from math import comb
    assert not positive((1+T)**2)
    assert positive(-T*(1+T*T))
    for n in range(2, 14):
        count = 0
        for h in connected(n):
            gap = W(h[:-1])*W(delete(h, 0)) - W(h)*W(delete(h[:-1], 0))
            if not positive(gap):
                raise ValueError((h, gap))
            count += 1
        assert count == comb(2*n-2, n-1)//n
        print(n, count, flush=True)
