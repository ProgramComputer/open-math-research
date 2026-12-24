"""Exact checks for the examples and unit payment rules. Python 3.10+."""
from functools import cache
from itertools import combinations


def edge_set(word):
    return frozenset(''.join(sorted(e)) for e in combinations(word, 2))


def clique_set(E, n):

    bigger = {v: set() for v in set(''.join(E))}
    for a,b in E:
        bigger[a].add(b)
    def generate(c,V):
        if len(c) == n:
            yield c
        else:
            for x in V:
                yield from generate(c+x,V & bigger[x])
    return set(generate('',set(bigger)))


def union(rows):
    return frozenset().union(*(edge_set(x) for x in rows))


def optimum(E):
    T = sorted(clique_set(E, 3))
    neighbors = [sum(1 << j for j, y in enumerate(T) if edge_set(x) & edge_set(y))
                 for x in T]

    @cache
    def best(mask):
        if not mask:
            return ()
        i = (mask & -mask).bit_length() - 1
        return max((T[i],) + best(mask & ~neighbors[i]),
                   best(mask ^ (1 << i)), key=len)
    out = best((1 << len(T)) - 1)
    assert len(union(out)) == 3 * len(out)
    return out


def profile(E, P):
    T = clique_set(E, 3)
    P = {''.join(sorted(o)) for o in P}
    A = union(P)
    assert P <= T and len(A) == 3 * len(P)
    Q = {q for n in (4, 5) for q in clique_set(E, n)
         if len(edge_set(q) & A) == 3 * (n-3) and
         sum(set(x)<=set(q) for x in P) == n-3}
    X = {x for x in P if not any(set(x)<=set(q) for q in Q)}
    D = union(X)
    R = E - D
    V = set(''.join(E))
    owners = {}
    marks = set()
    for x in sorted(X):
        tips = [v for v in V-set(x) if edge_set(x+v)-edge_set(x) <= R]
        if len(tips) == 0:
            continue
        assert len(tips) == 1
        for v in x:
            e = x.replace(v,'')
            owners[e] = x
            if edge_set(v+tips[0]) <= A:
                marks.add(e)
    pairs = {t for t in T if len(edge_set(t) & owners.keys()) == 2 and
             len(edge_set(t) & R) == 1}
    triples = {t for t in T-P if edge_set(t) <= owners.keys()}
    for t in pairs:
        assert (edge_set(t) & owners.keys()) <= marks
        ops = [next(iter(set(owners[e])-set(e))) for e in edge_set(t)&owners.keys()]
        a,b = ops
        assert any(a in q and b in r and len(q)==len(r)==4
                   and len(set(q)&set(r)) == 2 and a not in r and b not in q
                   for q in Q for r in Q)
    for t,u in combinations(pairs,2):
        if set(owners[e] for e in edge_set(t)&D) & set(owners[e] for e in edge_set(u)&D):
            assert edge_set(t)&edge_set(u)
    for t in triples:
        assert len(edge_set(t)&marks) >= 2
    return len(Q), len(X), len(marks), len(pairs), len(triples)


def examples():
    # The last three rows model ordinary, repeated-tip, and mixed collisions.
    # They are small test graphs, not all possible extensions of the pattern.
    cases = [
        ('single-pair', 'vabt vcds btpq dspq', 'ac', 'vab vcd btp dsp', 4),
        ('repeated-connector', 'zabt acds bcfr btpq dspq atjk frjk', 'cz',
         'zab acd bcf btp dsp atj frj', 7),
        ('bad-single-mark', 'bcxt acyt abzt txyzh tbmn tcpq', '',
         'bcx acy abz txh yzh tbm tcp', 8),
        ('distinct', 'zabt zcds zefr btpq dspq atjk frjk',
         'ac be', 'zab zcd zef btp dsp atj frj', 8),
        ('repeated-tip', 'zabt zcds zefs btpq dspq atjk fsjk', 'ac be',
         'zab zcd zef btp dsp atj fsj', 8),
        ('mixed', 'zabt zcds bsfr btpq dspq atjk frjk', 'ac',
         'zab zcd bsf btp dsp atj frj', 8),
    ]
    for name,cl,other,packing,n in cases:
        E = union(cl.split()+other.split())
        P = packing.split()
        assert union(P)<=E and len(union(P)) == 3*len(P)
        best = optimum(E)
        assert len(best) == n
        print(name, len(P), len(best), *best)
        if n == len(P):
            print("units, exceptional, marks, pair and triple demands", *profile(E,P))
    # Check an arbitrary triangle-free interaction pattern on each wing.
    for d in range(2,6):
        # Two K_{d,d} wings joined at a single owner; 4d-1 owners total.
        pool = iter("CDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789")
        left = ["B"] + [next(pool) for _ in range(2*d-1)]
        right = ["A"] + [next(pool) for _ in range(2*d-1)]
        sides = ["AB"] + ["A"+x for x in left[1:]] + ["B"+x for x in right[1:]]
        cl, P, cover = [], [], edge_set("!?")
        for w in sides:
            b,t = next(pool),next(pool)
            cl.extend([w+b+t,b+t+"!?"])
            P.extend([w+b,b+t+"!"])
            cover |= edge_set(w)|edge_set(b+t)
        for g in (left, right):
            cl.extend(x+y for x in g[:d] for y in g[d:])
        E = union(cl)
        r = len(sides)
        assert profile(E,P)==(r,r,r,2*d*d,0)
        assert len(cover)==2*r+1 and not clique_set(E-cover,3)
        print("two wings",d,"owners",r,"pairs",2*d*d,"cover",len(cover))



def cycles():
    for d in range(4,14):
        pool = iter(map(chr, range(300,1000)))
        cl, P, paid = [], [], set()
        a = [next(pool) for _ in range(d)]
        for i,x in enumerate(a):
            y = a[(i+1)%d]
            b,t,c,s,j,k,l,m = (next(pool) for _ in range(8))
            cl.extend(['v'+x+b+t,b+t+'pq','v'+t+j+k,x+y+c+s,x+s+l+m])
            P.extend(['v'+x+b,b+t+'p','v'+t+j,x+y+c,x+s+l])
            paid.update(edge_set(x+b)|edge_set(y+c))
        E = union(cl)
        assert profile(E,P)==(3*d,2*d,3*d,0,d)
        options = sorted('v'+x for x in a)
        assert len(options) == d
        T = [edge_set('v'+a[i-1]+a[i]) for i in range(d)]
        assert not any(t & paid for t in T)
        cost = next(i for i in range(d+1) if any(
            all(t & set(J) for t in T) for J in combinations(options,i)))
        assert cost == (d+1)//2
        assert len(clique_set(E,3))==21*d
        print('cycle', d,'marked-only residual cost',cost)


def payments():
    count = 0
    for f in ("0123","01234"):
        A = edge_set("012") | (edge_set("034") if len(f)==5 else frozenset())
        w = len(f)-3
        edges = edge_set(f)
        for n in range(2*w+1):
            for need in combinations(sorted(A),n):
                count += 1
                assert any(not clique_set(edges-set(C),3)
                           for C in combinations(edges,2*w+n//2)
                           if set(need)<=set(C))
        # Larger request sets are covered by all packed edges.
        assert not clique_set(edges-A,3)
    print("unit request cases",count)


def costs():
    # All subfamilies of the six pairs and four triples on four marks.
    edges = [e for e in range(16) if e.bit_count() in (2,3)]
    for mask in range(1 << len(edges)):
        fam = [e for i,e in enumerate(edges) if mask >> i & 1]
        charges = []
        covers = []
        for label in range(16):
            mono = sum((e & label) in (0,e) for e in fam)
            double = sum((3-e.bit_count()+1)*(e & label).bit_count()
                         *(e & ~label).bit_count() for e in fam)
            assert 2*mono == 2*len(fam)-double
            charges.append(mono)
            if all(e & label for e in fam):
                covers.append(label.bit_count())
        assert min(covers) <= (4+min(charges))//2
    print("mixed demand families", 1 << len(edges))


if __name__ == '__main__':
    costs()
    payments()
    examples()
    cycles()
    print('PASS')
