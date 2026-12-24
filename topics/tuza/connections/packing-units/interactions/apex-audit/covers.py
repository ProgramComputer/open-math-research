"""Independent local checks of covers, initial payments and the exploratory split test.

Use python3 -B covers.py with assertions enabled. No external libraries.
"""
from collections import Counter
from itertools import combinations, product


def subsets(s, low=0, high=None):
    for k in range(low, (len(s) if high is None else high) + 1):
        yield from map(frozenset, combinations(s,k))


def edge(i,j):
    return frozenset((i,j))


def pairs(s):
    return set(subsets(s,2,2))


def check_clique(n):
    v = set(range(n))
    edges = pairs(v)
    faces = [pairs(t) for t in subsets(v,3,3)]
    packs = [set.union(*p) for p in combinations(faces,n-3)
             if len(set.union(*p))==3*(n-3)]
    minimum = next(k for k in range(len(edges)+1)
                   if any(all(h&t for t in faces) for h in subsets(edges,k,k)))
    assert minimum == 2*(n-3)
    covers = {h for h in subsets(edges,minimum,minimum) if all(h&t for t in faces)}
    assert covers == {frozenset(pairs(q) | pairs(v-q)) for q in subsets(v,2,2)}
    discard, count = 0,0
    for p in packs:
        for a in v:
            for tips in subsets(v-{a}):
                if pairs(tips)&p:
                    continue
                assert len(tips)<=2
                required = {edge(a,x) for x in tips} & p
                assert len(required)<=n-3
                assert any(required<=h for h in covers)
                discard += 1
    for ends in subsets(v,0,n-1):
        for crosses in subsets(pairs(ends)):
            # Check every possible choice of an endpoint to discard in
            # case of overload, including redundant choices.
            for a in (ends if len(ends)>n-2 else [None]):
                required = {e for e in crosses if a not in e}
                assert any(required<=h for h in covers)
                count += 1
    assert (discard,count)=={4:(88,113),5:(555,1386)}[n]
    print('K',n,'covers',len(covers),'one-endpoint tests',discard,'end tests',count)


def check_payments():
    stats = Counter()
    for r in range(1,6):
        # Symbols 2r and 2r+1 are exterior tips, the latter without
        # an available spoke. A tip on a different base always has a spoke.
        domains = [[x for x in range(2*r+2) if x//2!=i] for i in range(r)]
        for tips in product(*domains):
            mutual = [(i,j) for i in range(r) if i<(j:=tips[i]//2)<r
                      and tips[j]//2==i]
            for omissions in product(*mutual):
                assert len(set(omissions))==len(omissions)
                purchased = {x for i in omissions for x in (2*i,2*i+1)}
                d = Counter(x for i,x in enumerate(tips) if i not in omissions)
                purchased.update(x for x in d if x!=2*r+1)
                required = sum(m-1 for m in d.values()) + int(2*r+1 in d)
                assert r-len(purchased)>=required
                stats[(r,len(omissions))] += 1
    assert sum(stats.values())==148390
    print('choice and omission tests',sum(stats.values()),dict(stats))


def compare_split(n):
    # Reconstruct the split test by placing the possible directed edges
    # into a bipartite digraph. Reject if a crossing pair can both point
    # across the partition away from one another.
    v = set(range(n))
    used = pairs({0,1,2}) | (pairs({0,3,4}) if n==5 else set())
    choices = [[q for q in subsets(v-{p},0,2) if not pairs(q)&used] for p in range(n)]
    failures = []
    splits = {frozenset((q,frozenset(v-q))) for q in subsets(v,2,2)}
    for out in product(*choices):
        def blocked(split):
            a,b = split
            return any((out[i]&b)-{j} and (out[j]&a)-{i} for i in a for j in b)
        if all(map(blocked,splits)):
            failures.append(sum(map(len,out)))
    print('split',n,len(failures),min(failures))
    assert (len(failures),min(failures))=={4:(98,5),5:(2092,5)}[n]


if __name__=='__main__':
    for n in (4,5):
        check_clique(n)
        compare_split(n)
    check_payments()
