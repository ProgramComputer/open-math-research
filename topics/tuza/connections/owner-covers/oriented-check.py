"""Uniform pairs, with the improved cancellation credit and orientation."""
from fractions import Fraction as Q
from math import prod

q = Q(137, 2000)
r = Q(3, 4)
t = Q(2, 25)
penalty = t*t/2


def omission(d):
    return (1-r**(d+1))/(d+1)


def cancellation(d):
    return (r**(d+1)-Q(1, 2)**(d+1))/(d+1)


def charge(inactive):
    a, b, c = [1-f for f in inactive]
    return a*b + b*c + a*c - 2*a*b*c


def compare(h, j, face):
    # Each entry has a preferred count and an ordinary count.
    # j is the number of slots with a prepaid label.
    F = [Q(1, 2)**g * r**o for g, o in face]
    total = q*sum(o for g, o in face)
    if h == 0:
        return total - charge(F)
    assert (h, j) != (1, 1)
    P = prod(F[:j])
    if j:
        total -= 1-sum(F)+P + Q(j, 4)
    else:
        total -= charge(F)
    bonuses = []
    for i in range(h):
        g = face[i][0]
        if not j:
            a, b = sorted({0, 1, 2}-{i})
            both = F[a]*F[b]
            loss = Q(face[a][0]+face[b][0], 4)*both
            coeff = 2*F[i]*(F[a]+F[b]-2*both-loss)
            credit = t*min(t*g, (F[a]+F[b])/8)-penalty*g
        elif i < j:
            others = sum(sum(face[z]) for z in range(j) if z != i)
            coeff = F[i]-P+F[i]*(1-r**others)
            credit = 0
        else:
            coeff = 2*F[i]
            credit = -penalty*g
        total += (omission(2)-q+coeff*cancellation(2))*g + credit
        if h == 3:
            extra = omission(1)-omission(2)-penalty/2
            extra += coeff*(cancellation(1)-cancellation(2))
            bonuses.append(g*extra)
    if h == 3:
        total += min(bonuses)
    return total


def rows(h, j):
    # Larger counts are covered by the simple lower bound in the note.
    for face in walk([], h, j, Q(1)+Q(j, 4)):
        yield face, compare(h, j, face)


def walk(face, h, j, budget):
    i = len(face)
    if i == 3:
        yield tuple(face)
        return
    g0 = int(i < h)
    maxg = int(budget // (omission(2)-q-penalty)) if g0 else 0
    for g in range(g0, maxg+1):
        left = budget - (omission(2)-q-penalty)*g
        for o in range(int(left//q)+1):
            if i and i != j and i != h and (g, o) < face[-1]:
                continue
            yield from walk(face + [(g, o)], h, j, left-o*q)


if __name__ == "__main__":
    assert __debug__
    assert omission(1)-omission(2) > penalty
    assert 1-r**6-6*q < 1-r**5-5*q
    assert 1-r**4-4*q < 1-r**5-5*q
    single = 1-2*(1-r**5-5*q)
    for s in (4, 5, 6, 7):
        credit = single+(omission(s-1)-q if s < 7 else 0)
        assert credit >= Q(1, s)
        print("single", s, "credit", credit, "slack", credit-Q(1, s))
    for h in range(4):
        for j in range(h+1):
            if (h, j) == (1, 1):
                continue
            n = 0
            best = None
            for face, diff in rows(h, j):
                n += 1
                assert diff >= 0, (h, j, face, diff)
                if best is None or (diff, face) < best:
                    best = diff, face
            print("face", h, j, "rows", n, "minimum", best[0], "at", best[1])
