"""Independent bounded stress test of the two exchanges on clique components.

Python 3.10+. Run python3 -B exchanges.py with assertions enabled.
Use every placement of the indicated vertices, including vertices outside
the component. Quotient only by permutations having the same list of
clique memberships. The test is supplementary. It does not certify graphs
of unrestricted size or assert that all tested local data are realizable.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from functools import cache


def pairs(vertices):
    return frozenset(frozenset(e) for e in combinations(vertices, 2))


def edge(i,j):
    return frozenset((i,j))


def split(q, side):
    return pairs(side) | pairs(q - side)


@cache
def local_packings(q):
    faces = [pairs(t) for t in combinations(q,3)]
    packings = {frozenset.union(*p) for p in combinations(faces,len(q)-3)
                if len(frozenset.union(*p)) == 3*(len(q)-3)}
    assert len(packings) == {4:4, 5:15}[len(q)]
    return packings


def components():
    # A center, possibly with one or two leaves. Distinct shared edges
    # may touch or be disjoint. The same shared edge can occur twice.
    for n in (4,5):
        q = frozenset(range(n))
        yield q, []
        for m in (4,5):
            h = edge(0,1)
            f = h | frozenset(range(n,n+m-2))
            yield q, [(f,h)]
            for s in range(m,6):
                for j in (h,edge(0,2),edge(2,3)):
                    g = j | frozenset(range(n+m-2,n+m+s-4))
                    yield q, [(f,h),(g,j)]
    # A single common-edge group without a center.
    for count in (2,3):
        for sizes in combinations_with_replacement((4,5),count):
            h, first, leaves = edge(0,1),2,[]
            for s in sizes:
                leaves.append((h | frozenset(range(first,first+s-2)),h))
                first += s-2
            yield frozenset(), leaves


def placements(qs,k):
    # Every unnamed location outside the component can be represented
    # by one new negative vertex. Within it, permute each class independently.
    blocks = {}
    for u in sorted(frozenset.union(*qs)):
        sig = tuple(u in q for q in qs)
        blocks.setdefault(sig,[]).append(u)
    groups = list(blocks.values()) + [list(range(-k,0))]
    def rec(values):
        if len(values)==k:
            yield values
            return
        for group in groups:
            if group:
                u = group.pop()
                yield from rec(values + (u,))
                group.append(u)
    yield from rec(())


def check_component(center, leaves):
    qs = ([center] if center else []) + [f for f,h in leaves]
    shared = frozenset(h for f,h in leaves)
    # An original unit packing uses no common edge.
    if any(not any(p.isdisjoint(shared) for p in local_packings(q)) for q in qs):
        return False
    total['shapes'] += 1
    support = frozenset.union(*map(pairs,qs))
    paid = frozenset().union(*(split(f,h) for f,h in leaves))
    impossible = frozenset().union(*(
        frozenset(edge(i,j) for i in q-r for j in r-q)
        for q,r in combinations(qs,2) if len(q&r)==2))
    # Compute every set of assigned edges that this component can avoid
    # by retaining its original packing cardinality. Require disjointness
    # on each common edge. No priority order or particular repacking rule.
    @cache
    def compatible(forbidden):
        states = {frozenset()}
        for q in qs:
            candidates = {p&shared for p in local_packings(q)
                          if p.isdisjoint(forbidden)}
            states = {s|p for s in states for p in candidates if s.isdisjoint(p)}
        return bool(states)
    assert compatible(frozenset())
    for k in (5,6):
        for labels in placements(qs,k):
            total['placements'] += 1
            a,b,c,d,x = labels[:5]
            if edge(a,b) in support or edge(c,d) in support:
                continue
            y = labels[-1] if k==6 else b
            ac,bd = edge(a,c),edge(b,d)
            page1 = {edge(a,x),edge(b,x)}
            page2 = {edge(c,y),edge(d,y)}
            path = frozenset({ac}|page1|page2)
            if not path.isdisjoint(impossible) or not path.isdisjoint(paid):
                continue
            if k==5:
                variants = ['opposite tip']
            else:
                variants = []
                if not any(x in q and y in q and (a in q or b in q)
                           and (c in q or d in q) for q in qs):
                    variants.append('two pages')
                # b,d,x,y in one unit W. If W touches this component along
                # an edge, W belongs to it since it has active endpoints b,d.
                w = frozenset((b,d,x,y))
                if pairs(w).isdisjoint(impossible) and (
                    pairs(w).isdisjoint(support) or any(w<=q for q in qs)):
                    if not frozenset((a,c,x,y))<=center:
                        variants.append('opposite unit')
            for kind in variants:
                demand = path if kind=='two pages' else frozenset(page1|{ac,bd})
                local = demand & support
                if not local:
                    continue
                total[kind] += 1
                assert compatible(local), (kind,center,leaves,labels,local)
                # Count cases actually requiring both distinct shared edges
                # for the two leaves, with an assignment in the center.
                if len(shared)==2 and not local.isdisjoint(pairs(center)):
                    if all(not any(h not in p and p.isdisjoint(local)
                                   for p in local_packings(f)) for f,h in leaves):
                        total['both leaves force use and center is assigned'] += 1
    return True


if __name__=='__main__':
    total = Counter()
    for center,leaves in components():
        check_component(center,leaves)
    assert total == Counter({"shapes":28, "placements":542257,
                             "opposite tip":6908, "two pages":32411,
                             "opposite unit":4046})
    print(dict(total))
