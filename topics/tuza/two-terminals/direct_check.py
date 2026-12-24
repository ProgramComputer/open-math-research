"""Check the stated coupling on small graphs and the partition argument at larger orders."""
from functools import lru_cache
from itertools import combinations

def definitions(n, allowed=None):
    vs = range(n)
    edge = {pair: 1 << k for k, pair in enumerate(combinations(vs, 2))}
    def clique(s):
        return sum(edge[pair] for pair in combinations(s, 2))
    triangles = [clique(t) for t in combinations(vs, 3)]
    if allowed is not None:
        full = allowed(edge)
        triangles = [t for t in triangles if t & full == t]
    spokes = sum(edge[i,j] for i in range(2) for j in range(2,n))

    @lru_cache(None)
    def cover(g):
        for t in triangles:
            if t & g == t:
                return 1 + min(cover(g ^ e) for e in edge.values() if t & e)
        return 0

    @lru_cache(None)
    def packing(g):
        return max((1 + packing(g ^ t) for t in triangles if t & g == t), default=0)

    @lru_cache(None)
    def all_obligations(g):
        """Return (packing size, packed spokes) pairs, including the empty packing."""
        result = {(0,0)}
        for t in triangles:
            if t & g == t:
                for p, s in all_obligations(g ^ t):
                    result.add((1 + p, s | (t & spokes)))
        return result

    def gain(g):
        return max(2*p - s.bit_count() - cover(g ^ s) for p,s in all_obligations(g))
    return edge, clique, cover, packing, gain, spokes

def check_small(n):
    edge, clique, cover, packing, gain, spokes = definitions(n)
    four_sets = [clique(t) for t in combinations(range(2,n),4)]
    counts = [[0,0,0], [0,0,0]]
    for g in range(1 << len(edge)):
        row = counts[any((g & q).bit_count() == 5 for q in four_sets)]
        row[0] += 1
        assert cover(g) <= 2 * packing(g)
        if g & edge[0,1]:
            continue
        if cover(g) == 2 * packing(g):
            row[1] += 1
            row[2] += int(packing(g) > 0)
            assert gain(g) == 0
        if (2 <= n-2 <= 4 and g == ((1 << len(edge)) - 1) ^ edge[0,1]):
            assert gain(g) == -1
    print(n, *counts)

def splits(k):
    for a in range(k+1):
        for b in range(k-a+1):
            for c in range(k-a-b+1):
                yield a,b,c,k-a-b-c

def check_book(d):
    # 0,1 are the terminals, 2,3 are the central vertices.
    def full_book(edge):
        return sum(e for (i,j),e in edge.items() if i < 4 and (i,j) != (0,1))
    edge, clique, cover, packing, gain, spokes = definitions(4+d, full_book)
    full = full_book(edge)
    count = 0
    for a,b,c,f in splits(d):
        labels = [3]*a + [1]*b + [2]*c + [0]*f
        for l in range(4):
            for r in range(4):
                g = full ^ spokes
                for j,t in enumerate([l,r]+labels,2):
                    for i in [0,1]:
                        if t >> i & 1:
                            g |= edge[i,j]
                value = gain(g)
                if d == 2 and g == full:
                    assert value == -1
                else:
                    assert value >= 0
                count += 1
    print("book",d,count)

def check_partition(n):
    """Enumerate intersection sizes of the four membership classes with the selected side."""
    m = n//2
    x = m + int(m%2 or n%2)
    y = n-x
    p = min(y, x-1+x%2) * (x//2)
    slack = 2*p - (x*(x-1) + y*(y-1))//2
    if m%2:
        assert slack >= 2
        return 0
    assert slack == 0 and y == m
    possibilities = [(a,b,c,d) for a,b,c,d in splits(m)
                     if (a+b)%2 == (a+c)%2 == 0 and (a,b,c)!=(2,0,0)]
    cases = 0
    for ab, a, b, neither in splits(n):
        assert any(i<=ab and j<=a and k<=b and l<=neither for i,j,k,l in possibilities)
        cases += 1
    return cases

if __name__ == "__main__":
    print("order and [total, tight nonadjacent, tight nonadjacent positive] for diamond-free J and for a diamond J")
    for n in range(2,7):
        check_small(n)
    print("even m cases through n=33", sum(check_partition(n) for n in range(7,34)))
    for d in range(2,6):
        check_book(d)
