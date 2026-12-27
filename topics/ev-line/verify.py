"""Reproduce the two supporting prices and check the parametric tables.

Python 3.9+, standard library. See the paper for the inequalities that
turn the equalities into a global bound on every feasible real competitor.
"""
from fractions import Fraction as Q


def require(test):
    if not test:
        raise ValueError("certificate check failed")


def profile(t, j):
    u, a, b, c = t+46, t+24, t+j, t
    B, C = {3: (32, 44), 4: (36, 39)}[j]
    # Cancel the free diagonal coefficient in the support inequality.
    A = Q(4*b*B - B*a - (B+C)*c, a)
    L = (a*(u-2*a+b), b*(a-2*b+c), c*(b-c))
    D = (A*u+(A+B)*b-4*A*a, (A+B)*a+(B+C)*c-4*B*b, (B+C)*b-2*C*c)
    require(A >= Q(B, 2) and D[0] < 0 and D[1] == 0 and D[2] < 0)
    require(u > a > b > c > 0 and min(L) > 0)
    return (A, B, C), L, D


def check():
    rates = []
    for j, n, expected in [(3, (24, 1560, 484), (-656, 0, -2076)),
                           (4, (147, 1764, 507), (-4984, 0, -276))]:
        prices, loads, D = profile(192, j)
        require(D == expected and max(n) <= 2000 and max(loads) <= 4000)
        p = [Q(v, m) for v, m in zip(loads, n)]
        require(0 < min(p) <= max(p) <= 10)
        require(p == [Q(48, k)**2 for k in prices])
        print("b =", 192+j, "loads", loads, "rates", *map(str, p))
        rates.append(p[2])
    require(rates[1] / rates[0] == Q(1936, 1521) > Q(5, 4))

    # Three points suffice for the polynomial identities after clearing
    # the one denominator a. Signs and order for all t are proved on paper.
    for t in (192, 193, 10**6):
        a = t+24
        for m in (1, 2):
            states = []
            for j in (3, 4):
                prices, loads, _ = profile(t, j)
                require(a*prices[0] == {3: 20*a-864, 4: 33*a-1080}[j])
                require(loads == {3: (a, 18*(t+3), 3*t), 4: (2*a, 16*(t+4), 4*t)}[j])
                counts = [v*(a*k)**m for v, k in zip(loads, prices)]
                require(all(x.denominator == 1 for x in counts))
                states.append(counts)
            require(all(x < y for x, y in zip(*states)))
            require(Q(4*t, states[1][-1]) / Q(3*t, states[0][-1]) == Q(44, 39)**m)
    print("PASS. Witness ratio 1936/1521. Family samples checked for both utilities.")


if __name__ == "__main__":
    check()
