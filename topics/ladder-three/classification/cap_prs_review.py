from flint import fmpq_poly
from components import rows


def strictly_interlaces(p, q):
    assert q.degree() == p.degree() + 1
    while p.degree() > 0:
        r = -(q % p)
        if r.is_zero() or r.degree() != p.degree() - 1 or r.leading_coefficient() <= 0:
            return False
        q, p = p, r / r.leading_coefficient()
    return True


def exact_scan(cap, limit):
    p = fmpq_poly([1])
    for n, coefficients in rows(cap, limit):
        q = fmpq_poly(coefficients)
        if not strictly_interlaces(p, q):
            return n - 1, n
        p = q


if __name__ == '__main__':
    for cap, limit in [(100, 33)] + [(i, 100) for i in range(1, 7)]:
        print(cap, limit, exact_scan(cap, limit), flush=True)
