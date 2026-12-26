"""Local inequality for the enlarged demand graph with one high-degree slot."""
from dataclasses import dataclass
from functools import cache
from fractions import Fraction


# Currency and probability values are integers in these units.
# Every division in the main calculation is checked for exactness.
U = (2**140) * 3**3 * 5**6 * 7
Q = 137 * U // 2000
T = 11 * U // 100
T2 = T * T // U
RHO = (0, 0, 0, 5 * U // 32, U // 2, U // 2, U // 2, U)


def div(n, d):
    q, rem = divmod(n, d)
    assert rem == 0
    return q


def prod(a, b):
    return div(a * b, U)


def donor_allowance(s):
    return (86 if s == 2 else 79) * U // 1000


@cache
def weights(s, degree):
    pairs = []
    for l in range(degree + 1):
        f = degree - l
        y = div(3**(f + 1) * U, 4**(f + 1))
        m = div((U - y) * 3**l, (f + 1) * 4**l)
        k = div(y - (U >> (f + 1)), (f + 1) * 2**l)
        pairs.append((m - Q + l * (7 * U // 64 - donor_allowance(s)), k))
    return pairs


@dataclass(frozen=True)
class Slot:
    lower: int
    size: int
    n: int
    g: int
    degree: int
    rho: int
    off: int
    beta: int
    gamma: int
    F: int
    S: int


def slots(h):
    """All relevant types. Other slots together lose at most 2/7."""
    for s in (0, 2, 3, 4, 5, 6, 7):
        if s and not h or h == 3 and s == 0 or h == 1 and s == 7:
            continue
        # When h >= 2, size six buys a cheaper label and has a
        # smaller quadratic penalty than size five. All else agrees.
        if h >= 2 and s == 6:
            continue
        rho = RHO[s]
        off = U - rho
        debit = div(rho, s) + prod(off, T2) if s else 0
        assert debit <= U // 7
        degree = min(s - 1, 3 if h == 2 else 2 if h == 3 else 5) if s else 0
        base = min(m for m, k in weights(s, degree)) if s else Q
        assert base >= U // 20
        for n in range(int(s > 0), 29):
            S = div(U * 3**n, 4**n)
            d = donor_allowance(s) - div(S, 24)
            if n >= 2:
                assert d >= U // 20
            for g in range(n + 1 if s else 1):
                F = div(U * 3**(n - g), 4**(n - g) * 2**g)
                lower = g * base + (n - g) * (min(Q, d) if s else Q) - debit
                if lower <= U + 2 * (U // 7):
                    yield Slot(lower, s, n, g, degree, rho, off,
                               off + prod(rho, F), off + prod(rho, S), F, S)


def names(face):
    return tuple((a.size, a.n, a.g) for a in face)



def check_face(face, h):
    a, b, c = face
    eta = prod(a.off, prod(b.off, c.off))
    free = U - prod(a.F, b.F) - prod(b.F, c.F) - prod(c.F, a.F) + 2 * prod(a.F, prod(b.F, c.F))
    net = -(prod(eta, free) + prod(U - eta, U - a.F - b.F - c.F)
            + prod(a.beta, prod(b.beta, c.beta)) - eta)
    for i, a in enumerate(face):
        if not a.size:
            net += Q * a.n
            continue
        b, c = face[i - 1], face[i - 2]
        bc = prod(b.F, c.F)
        both_off = prod(b.off, c.off)
        beta = prod(b.beta, c.beta)
        # A late request gets only a third of a possible rebate
        # when the face has more than one prepaid slot.
        fee = div(prod(a.S, U - div(prod(eta, bc), 2)
                       - div(prod(a.rho, beta + 2 * both_off), 3)), 24)
        d = donor_allowance(a.size) - fee
        z = a.n - a.g if d < Q else int(a.g == 0)
        net += (a.n - a.g - z) * Q + z * d
        # Conditional selection probability, clipped at 2T.
        gain = max(div(b.F + c.F, 2), b.F if not c.size else 0, c.F if not b.size else 0)
        x = min(2 * T, prod(U - a.S, prod(gain, both_off)))
        phi = prod(2 * T, x) - T2 - div(prod(x, x), a.size)
        net += prod(a.off, phi) - div(a.rho, a.size)
        if a.g:
            plain = b.F + c.F - 2 * bc - div((b.g + c.g) * bc, 4)
            gamma = prod(b.gamma, c.gamma)
            coef = prod(2 * a.F, prod(eta, plain) + a.off - eta)
            coef += prod(a.rho, prod(a.F, 2 * U - gamma - beta))
            assert coef >= 0

            def cheapest(deg):
                return a.g * min(m + prod(k, coef) for m, k in weights(a.size, deg))

            cost = cheapest(a.degree)
            net += cost
    return net


def run(h):
    types = sorted(slots(h), key=lambda a: a.lower)
    count = 0
    best = (U, ())
    for i, a in enumerate(types):
        for j in range(i, len(types)):
            b = types[j]
            if a.lower + 2 * b.lower > U:
                break
            for k in range(j, len(types)):
                c = types[k]
                if a.lower + b.lower + c.lower > U:
                    break
                if (a.size > 0) + (b.size > 0) + (c.size > 0) != h:
                    continue
                face = a, b, c
                slack = check_face(face, h)
                assert slack>=0, names(face)
                if slack < best[0]:
                    best = slack, names(face)
                count += 1
    print(h, len(types), count, Fraction(best[0], U), best[1], flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    print("h slot_types faces minimum_slack minimizing_slots")
    for h in range(4):
        run(h)

def high_slot():
    low=sorted(slots(3),key=lambda a:a.lower)
    high=sorted((x for x in slots(2) if x.size and x.degree==3 and x.g),key=lambda a:a.lower)
    best,count=(U,()),0
    for a in high:
        for j,b in enumerate(low):
            if a.lower+2*b.lower>U: break
            for k in range(j,len(low)):
                c=low[k]
                if a.lower+b.lower+c.lower>U: break
                face=a,b,c
                count+=1
                slack=check_face(face,3)
                assert slack>=0, names(face)
                best=min(best,(slack,names(face)))
    print("one high",len(high),count,Fraction(best[0],U),best[1],flush=True)
if __name__=='__main__':high_slot()
