"""Exact local checks for the odd-label schedules and degree-two moments."""

from fractions import Fraction as F
from itertools import product


def schedules(q, t):
    labels = range(q)
    edges = {(d, (d+1) % q) for d in labels} | {(0,4), (1,5)}
    edges = {tuple(sorted(e)) for e in edges}
    assert all(not ({tuple(sorted(w)) for w in ((a,b),(b,c),(a,c))} <= edges)
               for a,b,c in product(labels, repeat=3))
    tested = 0
    for (d,e), u, v, requested_shift in product(edges, range(t), range(t), range(t)):
        # Build the zero-coordinate matching missing d. Then force d,e.
        match = {((d+i) % q, (d+i+1) % q) for i in range(1,q,2)}
        pair, = [m for m in match if e in m]
        b, = set(pair) - {e}
        match.remove(pair)
        match.add((d,e))
        base = [((x,0),(y,0)) for x,y in match]
        base += [((x,i),((x+1)%q,-i)) for x in labels for i in range(1,(t+1)//2)]
        offsets = {d:u-requested_shift, e:v-requested_shift}
        seen = set()
        for shift in range(t):
            layer = set()
            used = set()
            for pair in base:
                ends = frozenset((k,(w+offsets.get(k,0)+shift)%t) for k,w in pair)
                assert tuple(sorted(k for k,w in ends)) in edges
                assert used.isdisjoint(ends) and ends not in seen
                used |= ends
                layer.add(ends)
                seen.add(ends)
            assert set(product(labels,range(t))) - used == {(b,shift)}
            if shift == requested_shift:
                assert frozenset(((d,u),(e,v))) in layer
        tested += 1
    return tested


def moments(dim, lam, h):
    # Enumerate all possible triples of normalized sign vectors in 'dim' dimensions.
    # Multiply all three entries of each coordinate by the first sign.
    def poly(z):
        return z**(2*h) + 2*h*lam**(2*h-1)*z
    gamma = -poly(-lam)/poly(1)
    beta = gamma/(1+gamma)
    def pair(x):
        return beta**2 + beta*(1-beta)*poly(x)/poly(1)
    assert pair(-lam) == 0 and pair(1) == beta
    p = [pair(1-F(2*i,dim)) for i in range(dim+1)]
    assert min(p) >= 0 and max(p) <= beta
    count = 0
    for a in range(dim+1):
        for b in range(dim-a+1):
            for c in range(dim-a-b+1):
                u,v,w = p[a+b],p[b+c],p[c+a]
                z = max(F(0),u+v-beta,u+w-beta,v+w-beta)
                assert z <= min(u,v,w,1-3*beta+u+v+w)
                table = [z, u-z, v-z, w-z, beta-u-v+z, beta-u-w+z,
                         beta-v-w+z, 1-3*beta+u+v+w-z]
                assert min(table)>=0 and sum(table)==1
                count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks.")
    print("prescribed links", sum(schedules(9,t) for t in (1,3,5,7)))
    print("sign triples by coordinate counts",
          sum(moments(dim,1-F(4,dim),h) for dim,h in ((10,1),(14,2),(20,4),(26,7))))
