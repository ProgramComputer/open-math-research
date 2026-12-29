"""Stress-test the abstract forest step of branches.md, independent of F."""
from collections import Counter
from itertools import combinations, product

counts = Counter()


def trees(n, h, r):
    # Head indices [0,h), root and witness indices [0,n-h).
    for edges in combinations(product(range(n-h), range(h)), n-1):
        adj = [set() for _ in range(n-h)]
        for v, a in edges:
            adj[v].add(a)
        if not all(adj) or len(set.union(*adj[:r])) < h:
            continue
        seen = set(adj[0])
        while True:
            new = set.union(*(aa for aa in adj if aa & seen))
            if new == seen:
                break
            seen = new
        if len(seen) == h:
            yield adj[:r], adj[r:]


def parts(heads):
    # Partition a root's slots into one or two branches, modulo exchange.
    for bits in product(range(2), repeat=len(heads)-1):
        yield dict(zip(sorted(heads), (0,) + bits))


def options(endpoints, tips):
    # Each endpoint fixes one incident slot, except a singleton binary
    # witness (only one endpoint label but two slots through one head).
    # Allow arbitrary combinations of unaries and binaries on the same U.
    yield ()
    if len(endpoints) == 1:
        for pair in combinations(tips[next(iter(endpoints))], 2):
            yield (pair,)
    for selected in product(*(tips[a] for a in sorted(endpoints))):
        candidates = [(x,) for x in selected] + list(combinations(selected,2))
        for mask in range(1, 1 << len(candidates)):
            picked = tuple(w for i,w in enumerate(candidates) if mask >> i & 1)
            if set(selected) == {x for w in picked for x in w}:
                yield picked


def check(branches, witnesses):
    counts["instances"] += 1
    real = {branch for row in branches for branch in row.values()}
    nodes = set(range(2 * len(branches)))
    forbid = {f: None for f in nodes - real}
    arcs = {v: {} for v in nodes}
    clauses = []
    for u, choices in enumerate(witnesses):
        for w in choices:
            clause = tuple(branches[i][a] for i, a in w)
            clauses.append(set(clause))
            if len(w) == 1:
                forbid[clause[0]] = (u,w)
            else:
                x,y = clause
                assert x//2 != y//2
                arcs[x][y^1] = arcs[y][x^1] = (u,w)
    possible = any(not any(c <= frozenset(pick) for c in clauses)
                   for pick in product(*(set(row.values()) for row in branches)))
    # Topological elimination. Check the path certificate whenever reached.
    done = set()
    while done != nodes:
        step = {x for x in nodes - done if set(arcs[x]) <= done}
        assert step
        done.update(step)
    paths = {f^1: [f^1] for f in forbid}
    pending = list(paths)
    while pending:
        x = pending.pop()
        for y in arcs[x]:
            if y not in paths:
                paths[y] = paths[x] + [y]
                pending.append(y)
    if not paths.keys() & forbid.keys():
        assert possible
        chosen = set(paths)
        undecided = nodes - chosen - {x^1 for x in chosen}
        while undecided:
            x = next(x for x in undecided if not undecided.intersection(arcs[x]))
            chosen.add(x)
            undecided -= {x, x^1}
        assert len(chosen) == len(branches) and chosen <= real
        assert not any(c <= chosen for c in clauses)
        counts["feasible"] += 1
        return
    assert not possible
    counts["infeasible"] += 1
    for f in paths.keys() & forbid.keys():
        path = paths[f]
        counts["paths"] += 1
        if len(path) == 1:
            counts["zero_length"] += 1
        cert = [forbid[path[0]^1], forbid[path[-1]]]
        for x,y in zip(path,path[1:]):
            u,w = arcs[x][y]
            if w[0][1] == w[1][1]:
                counts["singleton_binary"] += 1
            else:
                counts["longer_binary"] += 1
            cert.append((u,w))
        cert = [w for w in cert if w is not None]
        assert len({u for u,w in cert}) == len(cert)
        roots = {x//2 for x in path}
        assert len(roots) == len(path)
        required = {x for x in real if x//2 in roots}
        used = [branches[i][a] for u,w in cert for i,a in w]
        assert set(used) == required and len(used) == len(required)
        assert len(roots) + len(cert) == len(required) + 1


for n in range(2,9):
    for h in range(1,n):
        for r in range(1,n-h+1):
            for roots, us in trees(n,h,r):
                counts["trees"] += 1
                tips = [[(i,a) for i,row in enumerate(roots) if a in row] for a in range(h)]
                for divs in product(*(parts(row) for row in roots)):
                    branches = [{a:2*i+v for a,v in row.items()} for i,row in enumerate(divs)]
                    for ws in product(*(options(u,tips) for u in us)):
                        check(branches,ws)
print(dict(counts))
