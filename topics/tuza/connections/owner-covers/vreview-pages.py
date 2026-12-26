"""Independent local tests for the unequal-tip packing exchange.

The pages test enumerates coincidences of the vertices of the two
possible one-mark owners in the basic insertion. The comparison uses
the separations in the proof. It does not assume an upper degree bound,
or the existence of an ambient graph realizing the layout. The packing
test uses all maximum packings of a single K4 or K5.
"""
from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise RuntimeError('Enable assertions to run the tests.')


def edge(a, b):
    assert a != b
    return frozenset((a, b))


def clique(vertices):
    return {edge(a, b) for a, b in combinations(vertices, 2)}


def owner_options(allowed, domain):
    # Each extra vertex is a previous name or the next new name.
    # The mark bit distinguishes the two possible marked positions.
    yield None, None, None, domain
    for a in domain + ['W' + str(len(domain))]:
        if a not in allowed:
            continue
        more = domain + ([a] if a not in domain else [])
        for b in more + ['Z' + str(len(more))]:
            if b in allowed and b != a:
                for bit in [False, True]:
                    yield a, b, bit, more + ([b] if b not in more else [])


def compatible(owners, R, V):
    # Owners are edge-disjoint and their spokes are residual.
    exceptional = set()
    for xyz, tip in owners:
        face = clique(xyz)
        if face & exceptional:
            return False
        exceptional |= face
        for terminal in xyz:
            R.add(edge(terminal, tip))
    if R & exceptional:
        return False
    # Common residual neighbors on owner edges are unique.
    neighborhoods = {a: set() for a in V}
    for a,b in R:
        neighborhoods[a].add(b)
        neighborhoods[b].add(a)
    for a,b in exceptional:
        if len(neighborhoods[a] & neighborhoods[b]) != 1:
            return False
    return True


def run_pages(reserve=False):
    totals = Counter()
    # Equal private vertex, a path each way. The fourth vertex is p.
    for y, u in [('x', 'u'), ('t', 'u'), ('y', 'x')]:
        i,j,r,b,t,x,p,f,v,g,k,d = 'ijrbtxpfvgkd'
        U = {x,t,y,u,p}
        V = (U - {x,t}) | {f,v}
        W = (U - {y,u}) | {g,k}
        assert len(U) == len(V) == len(W) == 4
        for e in [d, 'e']:
            initial = sorted(U|V|W|{i,j,r,b,d,e})
            universe = set(initial) | {a+str(q) for q in range(len(initial),len(initial)+4)
                                      for a in 'WZ'}
            left = universe - U - V - {i,j,d}
            right = universe - U - W - {r,b,e}
            for w,z,first,more in owner_options(left, initial):
                # The reserve test treats w as the second terminal.
                # A second partner owner need not be realizable.
                if reserve and (not first or w in {r,b,g,k}):
                    continue
                for h,l,second,all_names in owner_options(right,more):
                    if h in (i,j) and x != y:
                        continue   # Lemma 1 of the exchange
                    if l in (i,j): # tip at b cannot be a root
                        continue
                    if z in (r,b): # tip at j cannot be a comparison root
                        continue
                    old = [((i,j,x),t), ((r,b,y),u), ((i,d,f),v), ((r,e,g),k)]
                    R = clique(U) | clique(V) | clique(W)
                    # A true bit indicates jz or bl packed. Name the
                    # packed spoke and keep the other spokes unused.
                    occupied, free = set(), set()
                    if w:
                        old.append(((j,d,w),z))
                        occupied.add(edge(j if first else d,z))
                        free |= {edge(w,z),edge(d if first else j,z)}
                    else:
                        R.add(edge(j,d))
                    if h:
                        if not w or set((b,e,h)) != set((j,d,w)):
                            old.append(((b,e,h),l))
                        elif z != l:
                            continue
                        occupied.add(edge(b if second else e,l))
                        free |= {edge(h,l),edge(e if second else b,l)}
                    else:
                        R.add(edge(b,e))
                    if occupied & free or not compatible(old,R,all_names):
                        continue
                    special = h in (i,j)
                    same = bool(h and w and set((b,e,h)) == set((j,d,w)))
                    if same:
                        assert special and j == h and e == d and w == b
                    # In the special case the third triangle hbx
                    # replaces the usual page. No beta switch is needed.
                    aa = ({i,j} - {h}) if special else {i,j}
                    bb = [r] if special else [r,e]
                    cc = [r] if special else [r,b]
                    totals['layouts'] += 1
                    totals['shared owner'] += int(same)
                    totals['root auxiliary'] += int(special)
                    totals['both virtual'] += int(bool(h and w))
                    totals['same third terminal'] += int(e == d)
                    for a, beta, c in product(aa,bb,cc):
                        pages = [(i,j,d),(a,x,t),(i,f,v),(r,b,e),(c,y,u),(beta,g,k)]
                        if w and not same:
                            pages.append((d if first and not reserve else j,w,z))
                        if h:
                            pages.append((h,b,x) if special else (e if second else b,h,l))
                        required = set().union(*(clique(tri) for tri in pages))
                        times = Counter(q for tri in pages for q in clique(tri))
                        overlaps = {q for q in times if times[q] > 1}
                        remote = set()
                        if w and not same:
                            remote.add(edge(w,z))
                            if first and not reserve:
                                remote.add(edge(d,z))
                        E = {edge(b,e)} if not h else set()
                        if h and not special:
                            E = {edge(h,l),edge(e if second else b,l)}
                        # Direct collisions can only be between a remote
                        # protection and an outside base source.
                        assert overlaps == remote & (E | {edge(beta,k)}), (old,pages,overlaps)
                        assert all(times[q] == 2 for q in overlaps)
                        assert len(overlaps & E) <= 1
                        assert beta == e or len(overlaps) <= 1
                        if len(overlaps) == 2:
                            totals['both after unrestricted switch'] += 1
                        elif overlaps:
                            totals['collisions at E' if E&overlaps else 'collisions at B'] += 1
                        else:
                            totals['disjoint before unit changes'] += 1
                        assert len(pages) == len(old)+2  # also remove the face of U
                        assert (required & clique(U)) == {edge(x,t),edge(y,u)}
                        assert (required & clique(V)) == {edge(f,v)}
                        assert (required & clique(W)) == {edge(g,k)}
                        assert required <= R | set().union(*(clique(tri) for tri,_ in old))
                        totals['insertions'] += 1
    print('Reserve' if reserve else 'Base',dict(sorted(totals.items())))


def run_local(n):
    V = list(range(n))
    triangles = [clique(s) for s in combinations(V,3)]
    packings = [set().union(*ps) for ps in combinations(triangles,n-3)
                if len(set().union(*ps)) == 3*(n-3)]
    assert len(packings) == {4:4,5:15}[n]
    counts = Counter()
    for old in packings:
        unused = clique(V)-old
        for request in old:
            changes = [P-old for P in packings if request not in P and len(P-old) == 2]
            assert len(changes) >= 2
            if n == 5:
                # The original center is the vertex not on an unused edge.
                center, = set(V)-set.union(*(set(e) for e in unused))
                switch = [F for F in changes if len(set.union(*(set(e) for e in F)))
                          == (3 if center in request else 4)]
                assert any(F|G == unused for F,G in combinations(switch,2))
                counts['complementary switches'] += 1
            for loss in unused:
                feasible = any(loss not in C for C in changes)
                assert feasible == (n == 5 or bool(request & loss))
                counts['single losses'] += 1
            for f,g in combinations(unused,2):
                if f & g:
                    continue
                if request & f and request & g:
                    assert any(C == unused-{f,g} for C in changes)
                    counts['two disjoint avoidances'] += 1
                for root in request - (f | g):
                    assert n == 5 and not any(root in e for e in unused)
                    counts['centered root'] += 1
            for root in request:
                other, = request-{root}
                # At a partner in a four-clique no remote loss
                # touching the tip can prevent omitting that tip.
                if n == 4:
                    touched = {e for e in unused if other in e and root not in e}
                    assert any(not (C & touched) for C in changes)
                    counts['partner omission'] += 1
                # Reserve and page spoke can be freed together.
                for h in V:
                    if h in request:
                        continue
                    assert any(not ({request,edge(root,h)}&P) for P in packings)
                    counts['joint freeing'] += 1
    print('K'+str(n),dict(sorted(counts.items())))


if __name__ == '__main__':
    run_pages()
    run_pages(reserve=True)
    run_local(4)
    run_local(5)
