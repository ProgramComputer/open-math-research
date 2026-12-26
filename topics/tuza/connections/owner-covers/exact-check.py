"""Exact finite checks for the maximum-support construction. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, perm, prod


def pairings(vertices):
    if not vertices:
        yield ()
        return
    for i in range(1, len(vertices)):
        head = ((vertices[0], vertices[i]),)
        for rest in pairings(vertices[1:i] + vertices[i+1:]):
            yield head + rest


def pairing_count(n):
    return prod(range(1, n, 2))


def exact_distribution(n, l):
    # Choose paired subset elements, pair them, inject remaining subset
    # elements into the complement, and pair all unused complement elements.
    return Counter({
        i: comb(l, 2*i)*pairing_count(2*i)*perm(n-l, l-2*i)*pairing_count(n-2*l+2*i)
        for i in range(l//2+1)
    })


def test_pairings():
    cases, samples = 0, 0
    for b in range(6, 65, 2):
        for length in range(b//4+1):
            law = exact_distribution(b, length)
            if b <= 14:
                assert law == Counter(sum(u < length and v < length for u, v in matching)
                                      for matching in pairings(tuple(range(b))))
                samples += sum(law.values())
            total = sum(law.values())
            assert total == pairing_count(b)
            mean = F(length*(length-1), 2*(b-1))
            assert sum(i*n for i, n in law.items()) == total*mean
            assert 1-F(law[0], total) >= mean-2*mean*mean
            upper = {0: F(1)}
            for j in range(length):
                p = F(length-j-1, b-2*length)
                upper = {r: upper.get(r-1, 0)*p + upper.get(r, 0)*(1-p)
                         for r in range(j+2)}
            assert sum(upper.values()) == 1
            for threshold in range(length+1):
                assert F(sum(n for i, n in law.items() if i >= threshold), total) <= sum(
                    n for i, n in upper.items() if i >= threshold)
            cases += 1
    print("pairing distributions", cases, "samples", samples)


def test_quadratic():
    cases = 0
    q = 12
    for c in (10, 100, 1000):
        for i in range(q+1):
            rho = F(i, q)
            u = rho-F(1, 2)
            for r in range(q+1):
                for t in range(q+1-r):
                    lhs = q*u*u+r+t-(1+F(24, c))*(
                        2*rho*r+2*(1-rho)*t-F(2*(r*r+t*t), q))
                    rhs = q*(u-F(r-t, q))**2+F((r+t)**2, q)-F(48*(r+t), c)
                    assert lhs >= rhs >= -F(576*q, c*c)
                    cases += 1
    print("quadratic comparisons", cases)


def edge(u, v):
    return min(u, v), max(u, v)


def triangle(u, v, w):
    return frozenset((edge(u, v), edge(v, w), edge(w, u)))


def test_packing():
    # One block, four auxiliary triangles and a clique on F_3^2.
    # Each x links to a block side and two new vertices. At x pair each
    # endpoint of the side to a different new vertex, forming two triangles.
    line_triangles = set()
    clique = list(range(8, 17))
    for i, j in combinations(range(9), 2):
        z = 3*((-(i//3)-(j//3)) % 3)+((-i-j) % 3)
        line_triangles.add(triangle(i+8, j+8, z+8))
    assert len(line_triangles) == 12
    red = {edge(0, 2), edge(1, 3)}
    sides = sorted(set(combinations(range(4), 2))-red)
    totals = Counter()
    for choices in product(range(4), repeat=3):
        packing = set(line_triangles)
        w = {e: 2 for e in combinations(clique, 2)}
        w.update({e: 0 for e in red})
        for index, (v, z) in enumerate(sides):
            aux = index+4
            w[edge(v, z)] = 3
            w[edge(v, aux)] = 3
            w[edge(z, aux)] = 0
            packing.add(triangle(v, z, aux))
        for i, x in enumerate(clique):
            a, b = sides[(choices[i//3]+i) % 4]
            for endpoint, leaf in [(a, 17+2*i), (b, 18+2*i)]:
                w[edge(x, endpoint)] = w[edge(x, leaf)] = 3
                w[edge(endpoint, leaf)] = 0
                packing.add(triangle(x, endpoint, leaf))
        color = set(w)-red
        assert set.union(*(set(T) for T in packing)) == color
        assert len(color) == 3*len(packing)
        assert sum(w.values()) == 6*len(packing)
        contacts = set()
        for vertices in combinations(range(35), 3):
            tri = triangle(*vertices)
            if not tri <= w.keys():
                continue
            assert len(tri & color) >= 2
            assert sum(w[e] for e in tri) >= 6
            if tri & red:
                contacts.add(tri)
            totals["triangles"] += 1
        assert len(contacts) == 4
        assert all(len(A & B) == 1 for A, B in combinations(contacts, 2))
        totals["packings"] += 1
    print("packing examples", totals["packings"], "triangles checked", totals["triangles"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    test_pairings()
    test_quadratic()
    test_packing()
