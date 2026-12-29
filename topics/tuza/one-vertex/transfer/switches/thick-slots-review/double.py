"""Actual double-exposure instances. Run python3 -B double.py with assertions."""
from collections import defaultdict
from itertools import combinations, product


def edge(a,b):
    assert a!=b
    return tuple(sorted((a,b)))


def sides(tri):
    return {edge(a,b) for a,b in combinations(tri,2)}


def union(sets):
    return set().union(*sets)


def test(word, mode='tree', extra=False):
    # Except for a possible formal choice, roots have left branches of
    # length one and right branches of length two. Link the right end
    # to the next left by a singleton (s) or a path (p). A cycle links
    # the last right to the first left.
    cycle = mode == 'cycle'
    formal = mode in ('forced','formal')
    conflict = mode in ('formal','conflict')
    n = len(word) + int(not cycle)
    assert n >= 1 and (not cycle or n >= 2)
    owners, O, M, free = [], set(), set(), set()
    roots, children, witnesses = [], [], []
    front, arm = {}, {}
    def slot(i, side, h, b, r):
        owners.append((h,b,r))
        arm[h,r] = (i,side)
        front[r] = h
        for k in range(2):
            v = f'V{r}{k}'
            owners.append((h,f'd{r}{k}',v))
            O.add(edge(r,v))
    def record(collection, *labels):
        collection.append(labels)
    for i in range(n):
        l,r,t,u = (f'{s}{i}' for s in 'LRTU')
        a,h,b,c = (f'{s}{i}' for s in 'ahbc')
        g = f'a{(i+1)%n}' if i < len(word) and word[i]=='s' else f'g{i}'
        if i == 0 and formal:
            free.add((b,l))
        else:
            slot(i,0,a,b,l)
        slot(i,1,h,b,r)
        M.add(edge(l,r))
        record(roots,edge(l,r))
        owners.append((h,c,u))
        slot(i,1,g,c,t)
        O.add(edge(r,u))
        M.add(edge(u,t))
        record(children,edge(r,u),edge(u,t))
    for i,k in enumerate(word):
        t,l = f'T{i}',f'L{(i+1)%n}'
        if k=='s':
            assert front[t]==front[l]
            O.add(edge(t,l))
            record(witnesses,edge(t,l))
        else:
            assert k=='p'
            x,y,w = f'X{i}',f'Y{i}',f'w{i}'
            owners.extend([(front[t],w,x),(front[l],w,y)])
            O.update((edge(t,x),edge(y,l)))
            M.add(edge(x,y))
            record(witnesses,edge(t,x),edge(x,y),edge(y,l))
    if not cycle and mode != 'forced':
        # One free leg forbids the last right branch. An optional second
        # free leg forbids the first left, so a conflict path now exists.
        for r in ([f'T{n-1}','L0'] if mode=='conflict' else [f'T{n-1}']):
            u,v,d = f'A{r}',f'B{r}',f'e{r}'
            owners.append((front[r],d,u))
            free.add((d,v))
            O.add(edge(r,u))
            M.add(edge(u,v))
            record(witnesses,edge(r,u),edge(u,v))
    if extra:
        # Give every ordinary gain label an additional contact. Both its
        # legs are thick and inactive, so the extra choice will be paid.
        for j,(s,t) in enumerate(sorted(O)):
            if s.startswith('V') or t.startswith('V'):
                continue
            z = f'z{j}'
            for k,r in enumerate((s,t)):
                v = f'W{j}_{k}'
                owners.extend([(z,f'f{j}_{k}',r),(z,f'm{j}_{k}',v)])
                O.add(edge(r,v))
    # Reconstruct all triangles from the edges.
    q = len(owners)
    H = {h for a,b,t in owners for h in (a,b)}
    B = {edge(a,b) for a,b,t in owners}
    owner = {(h,t):i for i,(a,b,t) in enumerate(owners) for h in (a,b)}
    assert len(owner)==2*q and len(B)==q and free.isdisjoint(owner)
    assert len(union(map(set,M))) == 2*len(M) and O.isdisjoint(M)
    legs = set(owner)|free
    G = B|M|O|{edge(*l) for l in legs}|{edge('x',h) for h in H}
    D = defaultdict(set)
    for a,b in G:
        D[a].add(b)
        D[b].add(a)
    for a,b in B:
        seen = {a}
        for _ in range(4):
            seen |= {v for h in seen for v in D[h]&H if edge(v,h)!=edge(a,b)}
        assert b not in seen
    Fplus = {(a,b,c) for a,b in G for c in D[a]&D[b] if b<c}
    F = {t for t in Fplus if 'x' not in t}
    assert {t for t in F if len(set(t)&H)==2} == {tuple(sorted(t)) for t in owners}
    leg_edges = {edge(*l) for l in legs}
    assert all(len(sides(t)&leg_edges)==2 for t in F)
    # Each F triangle consumes two legs, giving q unless two free legs
    # are present. For K each ordinary contact loses one of two bases.
    assert len(legs)//2 == q+int(conflict)
    contacts, marks = defaultdict(list), defaultdict(set)
    for tri in F:
        if len(set(tri)&H)!=1:
            continue
        h, = set(tri)&H
        l = edge(*(set(tri)-H))
        pair = {(h,t) for t in l}
        contacts[l].append(pair)
        if l in O:
            assert pair<=set(owner) and len({owner[g] for g in pair})==2
            for g in pair:
                marks[g].add(l)
    assert all(not (marks[a,t] and marks[b,t]) for a,b,t in owners)
    assert set(contacts)==O|M
    thick = {l for l in legs if len(marks[l])>=2}
    assert set(arm)<=thick
    inactive = thick-set(arm)
    assert bool(inactive)==extra and all(h.startswith('z') for h,t in inactive)
    thin = set(range(q))-{owner[l] for l in thick}
    back = {l for l in owner if l not in thick and owner[l] not in thin}
    def touched(pair):
        return {owner[g] for g in pair if g in owner}&thin
    adj = defaultdict(set)
    for l, options in contacts.items():
        for pair in options:
            for i in touched(pair):
                adj[l].add(i)
                adj[i].add(l)
    # Every recorded sequence is an entire original surplus tree. Every
    # surviving choice in its path uses exactly its incident thin owners.
    used, allpairs, surplus, forbidden = set(),{},set(),[]
    for path in roots+children+witnesses:
        assert not used.intersection(path)
        used.update(path)
        pairlist = []
        for l in path:
            choices = contacts[l]
            assert len(choices)==1+int(extra and l in O)
            pair, = [w for w in choices if w.isdisjoint(inactive)]
            assert touched(pair)==adj[l]
            pairlist.append(pair)
            allpairs[l]=pair
        legs_used = union(pairlist)
        assert len(legs_used)==2*len(path)
        ids = union(map(touched,pairlist))
        assert len(ids)==len(path)-1 and not ids&surplus
        surplus |= ids
        assert {frozenset(adj[k]) for k in ids} == {
            frozenset((a,b)) for a,b in zip(path,path[1:])}
        status = (len(legs_used&thick),len(legs_used&back),len(legs_used&free))
        if path in roots:
            assert status==((0,1,1) if formal and path==roots[0] else (0,2,0))
        elif path in children:
            assert status==(1,1,0)
        else:
            assert status in [(2,0,0),(1,0,1)]
            forbidden.append({arm[l] for l in legs_used&thick})
    affordable = set(contacts)-used
    assert len(affordable)==len(thin-surplus)
    assert union(adj[l] for l in affordable)==thin-surplus
    assert all(len(adj[l])==1 for l in affordable)
    assert all(len(adj[k])==1 for k in thin-surplus)
    # Enumerate branch selections directly and compare to the chain.
    if formal:
        forbidden.append({(0,0)})
    solutions=[sel for sel in product((0,1),repeat=n)
               if all(any(sel[i]!=k for i,k in rule) for rule in forbidden)]
    if conflict:
        assert not solutions
        # All roots/children and all unary/binary witnesses supply a
        # single augmenting path. Check the resulting packing in F.
        removed = surplus|{owner[g] for g in arm}
        packing = [tuple(sorted(t)) for i,t in enumerate(owners) if i not in removed]
        for lab,pair in allpairs.items():
            h, = {h for h,t in pair}
            packing.append(tuple(sorted((h,*lab))))
        assert set(packing)<=F and len(packing)==q+1
        assert len(union(map(sides,packing)))==3*(q+1)
        print(mode,word or '-', 'extra',extra,'q',q,'packing',q+1)
        return
    # Construct the actual cover, including the cycle purchase and all
    # inactive front payments.
    paid = set(affordable)|union(map(set,roots))
    heads = set()
    if cycle:
        heads = set(front.values())
        assert len(heads)==3*n-word.count('s')
        bought = set(arm)
        assert len(solutions)==2
    else:
        assert solutions==[(int(formal),)*n]
        bought = {g for g,(i,k) in arm.items() if solutions[0][i]!=k}
    switched = {g for g in thick if g[0] in heads}
    skip = {lab for lab,pair in allpairs.items() if pair&bought}
    for path in children+witnesses:
        skipped = len(skip.intersection(path))
        if path in children:
            assert skipped == int(cycle or not formal)
        else:
            assert skipped == (2 if cycle and len(path)>1 else 1)
        paid.update(set(path)-skip)
    base = {edge(a,b) for i,(a,b,t) in enumerate(owners)
            if i not in {owner[g] for g in switched}}
    cover = base|paid|{edge(*g) for g in inactive|switched|bought}|{edge('x',h) for h in heads}
    assert len(cover)==2*q and all(sides(t)&cover for t in Fplus)
    print(mode,word or '-', 'extra',extra,'q',q,'roots',n,'inactive',len(inactive),
          'spokes',len(heads),'cover',len(cover))


if __name__=='__main__':
    for e in (False,True):
        for w in ('','s','p','spsp'):
            test(w,'tree',e)
            test(w,'conflict',e)
            test(w,'forced',e)
            test(w,'formal',e)
        for w in ('ss','pp','psps'):
            test(w,'cycle',e)
