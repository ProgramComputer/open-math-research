"""Targeted graph tests for the single-exposure argument. Run with assertions enabled."""
from collections import defaultdict
from itertools import combinations, product
from functools import reduce
from operator import or_


def edge(a, b):
    assert a != b
    return tuple(sorted([a, b]))


def union(sets):
    return reduce(or_, sets, set())


def sides(t):
    return {edge(*e) for e in combinations(t, 2)}


def graph(types):
    """s = singleton, p = path, w = repeated thick leg, o = open."""
    owners, free, ordinary, matching, links = [], set(), set(), set(), []
    for j, mode in enumerate(types):
        def name(s):
            return f'{s}_{j}'
        # One root and a chain of c-1 children.
        c = {'s': 4, 'p': 3, 'w': 1, 'o': 2}[mode]
        hs = [name(f'h{i%3}') for i in range(c)]
        rs = [name(f'R{i}') for i in range(c)]
        for i, (h, r) in enumerate(zip(hs, rs)):
            b, u = name(f'b{i}'), name(f'U{i}')
            owners.append((h, b, r))
            matching.add(edge(u, r))
            if i:
                owners.append((hs[i-1], b, u))
                ordinary.add(edge(rs[i-1], u))
            else:
                free.add((b, u))
            # Make hR thick using two fresh pendant owners.
            for k in range(2):
                v = name(f'V{i}{k}')
                owners.append((h, name(f'd{i}{k}'), v))
                ordinary.add(edge(r, v))
        if mode == 's':
            ordinary.add(edge(rs[0], rs[-1]))
        if mode in 'pw':
            m = 2 if mode == 'p' else 6
            chain = [hs[0]] + [name(f'a{i}') for i in range(m-1)] + [hs[-1]]
            ts = [name(f'T{i}') for i in range(m)]
            for i, t in enumerate(ts):
                owners.append((chain[i], chain[i+1], t))
                if i:
                    (matching if i % 2 else ordinary).add(edge(ts[i-1], t))
            ordinary.update([edge(rs[0], ts[0]), edge(rs[-1], ts[-1])])
            links.append(ts[:2])
    # Join all p/w witnesses into the same tree via one extra ordinary label
    # per bridge. On the new owners, matching contacts use the same leg as
    # the ordinary contact. Neither bridge direction supports a gain.
    for j, ((r, u), (s, v)) in enumerate(zip(links, links[1:])):
        z = f'z{j}'
        owners.extend([(z, f'l{j}', r), (z, f'f{j}', s)])
        free.update([(z, u), (z, v)])
        ordinary.add(edge(r, s))
    return owners, free, ordinary, matching


def check(types):
    owners, free, O, M = graph(types)
    q = len(owners)
    H = {h for a, b, t in owners for h in (a, b)}
    B = {edge(a, b) for a, b, t in owners}
    owner = {(h, t): i for i, (a, b, t) in enumerate(owners) for h in (a, b)}
    L = set(owner) | free
    assert free.isdisjoint(owner) and len(owner) == 2*q and len(B) == q
    assert all(t.isupper() and h in H for h, t in L)
    assert len(union(map(set, M))) == 2*len(M) and O.isdisjoint(M)
    G = B | O | M | {edge(*l) for l in L} | {edge(h, 'x') for h in H}
    D = defaultdict(set)
    for a, b in G:
        D[a].add(b)
        D[b].add(a)
    Fplus = {(a, b, c) for a, b in G for c in D[a]&D[b] if b < c}
    F = {t for t in Fplus if 'x' not in t}
    K = {t for t in Fplus if sides(t).isdisjoint(M)}
    for a, b in B:
        # Girth at least 6 on heads.
        seen = {a}
        for _ in range(4):
            seen |= {v for h in seen for v in D[h]&H if edge(v,h) != edge(a,b)}
        assert b not in seen
    assert all(len(set(t)&H) in (1,2) for t in F)
    assert {tuple(sorted(t)) for t in owners} == {t for t in F if len(set(t)&H)==2}
    # No alternates. In K each contact forces the loss of one of the
    # two bases on its legs. Different disjoint contacts charge disjoint pairs.
    contacts = defaultdict(list)
    tags = defaultdict(set)
    for t in F:
        if len(set(t)&H) == 2:
            continue
        h, = set(t)&H
        label = edge(*(set(t)-H))
        legs = {(h,t) for t in label}
        contacts[label].append(legs)
        assert legs & set(owner)
        if label in O:
            assert legs <= set(owner)
            for l in legs:
                tags[l].add(label)
    assert set(contacts) == M | O
    assert all(not (tags[a,t] and tags[b,t]) for a,b,t in owners)
    for label in O:
        for legs in contacts[label]:
            i, j = [owner[l] for l in legs]
            assert i != j
            assert len(set(owners[i][:2])&set(owners[j][:2])) == 1
    assert len(K) == 2*q + sum(len(contacts[l]) for l in O)
    # In F, replace each bridge contact at z by an owner of a packed
    # leg at z. Owners chosen by disjoint such contacts are distinct, and
    # no other triangle can block them. In each original component only
    # one free leg remains, so counting legs gives rank <= q there.
    part = defaultdict(set)
    for i,(a,b,t) in enumerate(owners):
        if a.startswith('z'):
            assert D[b] == {a,t,'x'}
        else:
            part[t.split('_')[-1]].update([(a,t),(b,t)])
    for h,t in free:
        if not h.startswith('z'):
            part[t.split('_')[-1]].add((h,t))
    for t in F:
        if not any(h.startswith('z') for h in t):
            legs = {(h,u) for h in set(t)&H for u in set(t)-H}
            assert len(legs)==2 and any(legs <= v for v in part.values())
    assert sum(len(v)//2 for v in part.values()) + sum(a.startswith('z') for a,b,t in owners) == q
    # Recover surplus trees from the actual contacts.
    thick = {l for l in L if len(tags[l]) >= 2}
    thin = set(range(q)) - {owner[l] for l in thick}
    opp = {l for l in owner if owner[l] not in thin and l not in thick}
    slot = {l:next(u for u in thick if owner[u]==owner[l]) for l in opp}
    def touches(ch):
        return {owner[l] for l in ch if l in owner} & thin
    adj = defaultdict(set)
    for lab, cs in contacts.items():
        for i in union(map(touches,cs)):
            adj[lab].add(i)
            adj[i].add(lab)
    todo, trees, paid = set(contacts)|thin, [], set()
    while todo:
        comp = {next(iter(todo))}
        while True:
            new = comp | union(adj[v] for v in comp)
            if new == comp:
                break
            comp = new
        todo -= comp
        labels = comp-thin
        if len(labels) <= len(comp&thin):
            paid |= labels
            continue
        assert len(labels) == len(comp&thin)+1
        assert all(len(adj[i])==2 for i in comp&thin)
        # Enumerate weak gains as paths directly in the incidence tree.
        def paths(path, ids):
            yield path, ids
            for i in adj[path[-1]]-set(ids):
                v, = adj[i]-{path[-1]}
                yield from paths(path+[v], ids+[i])
        gains = []
        for start in labels:
            for path, ids in paths([start],[]):
                if path[-1] < start:
                    continue
                opts = [[c for c in contacts[v] if touches(c)==set(ids[max(0,j-1):j+1])]
                        for j,v in enumerate(path)]
                for choices in product(*opts):
                    if any(any(owner.get(l)==i for l in choices[j]&choices[j+1])
                           for j,i in enumerate(ids)):
                        continue
                    used = union(choices)
                    gains.append((path, choices, used&thick, {slot[l] for l in used&opp}))
        trees.append((labels, gains))
    # Process a root/child for every available suitable gain.
    rem = set(range(len(trees)))
    parent, unpaid, incoming = {}, {}, {}
    def process(i, gain, older=None):
        path, choices, new, opposite = gain
        assert len(union(choices)) == 2*len(path) and len(opposite)==1
        u, = opposite
        assert u[1] not in {v[1] for v in unpaid}
        rem.remove(i)
        unpaid[u] = i
        parent[i] = older
        if older is not None:
            incoming[i], = [path[j] for j,c in enumerate(choices) if c&new]
    for i in list(rem):
        for g in trees[i][1]:
            if not g[2]:
                process(i,g)
                break
    while True:
        step = [(i,g) for i in rem for g in trees[i][1] if len(g[2])==len(g[3])==1
                and g[2]<=set(unpaid)]
        if not step:
            break
        i,g = step[0]
        process(i,g,unpaid[next(iter(g[2]))])
    assert set(unpaid) == thick
    def root(i):
        while parent[i] is not None:
            i = parent[i]
        return i
    witnesses = {}
    for i in rem:
        for path, choices, legs, others in trees[i][1]:
            assert not others
            roots = {root(unpaid[l]) for l in legs}
            r, = roots
            witnesses[r] = (i, {path[0],path[-1]}, legs)
    assert len(witnesses)==len(types)-types.count('o')
    assert len({i for i,_,_ in witnesses.values()}) == types.count('s')+int(any(k in 'pw' for k in types))
    assert sum(len(legs)==1 for i,ls,legs in witnesses.values()) == types.count('w')
    forced = set()
    chosen = {l for l,i in unpaid.items() if root(i) in witnesses}
    heads = set()
    for i,labels,legs in witnesses.values():
        assert forced.isdisjoint(labels)
        forced |= labels
        if len(labels)==1:
            assert len(legs)==2
            h, = {h for h,t in legs}
            heads.add(h)
    forced |= {lab for i,lab in incoming.items() if root(i) in witnesses}
    assert all(len(contacts[lab])==1 and contacts[lab][0]&chosen for lab in forced)
    for labels,_ in trees:
        paid |= labels-forced
    switched = {l for l in thick if l[0] in heads}
    native = {edge(a,b) for i,(a,b,t) in enumerate(owners) if i not in {owner[l] for l in switched}}
    cover = native | {edge(h,'x') for h in heads} | {edge(*l) for l in chosen|switched} | paid
    assert all(sides(t)&cover for t in Fplus)
    assert len(cover)==2*q-max(0,types.count('w')+types.count('p')-1)
    print(types, 'q', q, 'processed', len(parent), 'terminal trees', len(rem),
          'forced', len(forced), 'cover', len(cover))


if __name__ == '__main__':
    for types in ('s', 'p', 'w', 'o', 'pw', 'ppp', 'www', 'sppwwso'):
        check(types)
