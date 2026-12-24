"""Reconstruct the instances from endpoint projections. Python 3.10+."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product


def small():
    # Alternate the two monochrome perfect matchings, with a shared ninth color.
    colors = [[(s, s+1), (s+2, s+3)] if not side else [(s+1, s+2), (s, s+3)]
              for s in range(0, 16, 4) for side in (0, 1)]
    colors.append([(16, 17)] + [(u, u+4+(0, 1, -1, 0)[u % 4])
                   for u in (0, 1, 2, 3, 8, 9, 10, 11)])
    edges = {e for group in colors for e in group}
    assert len(edges) == 25 and (4, 6) not in edges
    assert all(len(set(sum(g, ()))) == 2*len(g) for g in colors)
    assert all(set(combinations(t, 2)) - edges for t in combinations(range(18), 3))
    assert Counter(v for g in colors[:-1] for e in g for v in e) + Counter({16:2, 17:2}) == Counter({v:2 for v in range(18)})
    @cache
    def vc(E):
        if not E:
            return 0
        return 1 + min(vc(frozenset(f for f in E if u not in f)) for u in min(E))
    # After each color, count all choices by their remaining available vertices.
    ways = Counter({frozenset(range(18)):1})
    for group in colors:
        new = ways.copy()
        for free, count in ways.items():
            for pair in group:
                if free.issuperset(pair):
                    new[free.difference(pair)] += count
        ways = new
    counts = Counter()
    for free, count in ways.items():
        counts[(18-len(free))//2] += count
    assert vc(frozenset(edges)) == 11 and max(counts) == 5
    print("small", vc(frozenset(edges)), sorted(counts.items()))


def graph(n, H, t, cycle=False):
    H = set(tuple(sorted(e)) for e in H)
    deg = Counter(i for e in H for i in e)
    bound = 4*max(deg.values())
    assert 2*bound <= t
    domains = [range(n), range(n), range(t), range(t)]
    # Each vertex has three specified coordinates and one omitted coordinate.
    # All pairs with distinct omissions agreeing on the other two form edges.
    pts = []
    bytag = []
    for tag in range(4):
        subset = []
        for v in product(*[[-1] if r==tag else a for r,a in enumerate(domains)]):
            subset.append(len(pts))
            pts.append(v)
        bytag.append(subset)
    left = len(bytag[0])+len(bytag[1])  # c and d' vertices have index below left
    E = set()
    position = {}
    within = defaultdict(set)
    for a,b in combinations(range(4),2):
        r,s = sorted({0,1,2,3} - {a,b})
        index = defaultdict(list)
        for y in bytag[b]:
            q = pts[y]
            index[q[r],q[s]].append(y)
        for x in bytag[a]:
            p = pts[x]
            for y in index[p[r],p[s]]:
                key = tuple(map(max,p,pts[y]))
                E.add((x,y))
                position[x,y] = key
                within[key].add((x,y))
    # Construct product graphs by pair adjacency. Use different permutations
    # of the full color palette in different layers, including endpoint colors.
    gl = {}
    for tag in [2,3]:
        layers = defaultdict(list)
        for x in bytag[tag]:
            layers[pts[x][5-tag]].append(x)
        for h, vertices in layers.items():
            used = defaultdict(set)
            for x,y in combinations(vertices,2):
                i,j = pts[x][:2]
                I,J = pts[y][:2]
                if (i==I and (j,J) in H) or (j==J and (i,I) in H):
                    forbidden = used[x] | used[y]
                    p = next((h-z-1)%bound for z in range(bound) if (h-z-1)%bound not in forbidden)
                    gl[x,y] = p + (3-tag)*bound
                    E.add((x,y))
                    used[x].add(p)
                    used[y].add(p)
    N,L = n*n*t*t,4*n*len(H)*t
    assert len(gl)==L and len(E)==6*N+L and len(within)==N
    assert all(len(g)==6 for g in within.values())
    assert {0, bound-1, bound, 2*bound-1} <= set(gl.values())
    B = {(x,y) for x,y in E if x < left <= y}
    Z = E - B
    assert len(B)==4*N and len(Z)==2*N+L
    adj = defaultdict(set)
    for x,y in E:
        adj[x].add(y)
        adj[y].add(x)
    # Enumerate triangles by testing edges between later neighbors.
    celltri = defaultdict(list)
    byglobal = Counter()
    covers = Counter()
    picked = set()
    picked_cells = set()
    J = defaultdict(set)
    rg = defaultdict(set)
    coloruse = set()
    for x in adj:
        for y,z in combinations(sorted(u for u in adj[x] if x<u),2):
            if (y,z) not in E:
                continue
            tr = {(x,y), (x,z), (y,z)}
            assert len(tr & Z) == 1 and len(tr & B) == 2
            c, = tr & Z
            u,v = tr & B
            assert v not in J[u] and (u,c) not in coloruse and (v,c) not in coloruse
            coloruse.update([(u,c),(v,c)])
            J[u].add(v)
            J[v].add(u)
            if c in gl:
                byglobal[c]+=1
                rg[u].add(v)
                rg[v].add(u)
                w = 2
                k,l = pts[x][2:]
                if (l-k)%t == gl[c]:
                    assert not picked.intersection(tr)
                    assert position[u]!=position[v] and not {position[u],position[v]} & picked_cells
                    picked_cells.update([position[u],position[v]])
                    picked.update(tr)
            else:
                assert position[u]==position[v]==position[c]
                i,j,k,l = position[c]
                celltri[position[c]].append(tr)
                w = 2*t-1 if c[0]<left else 2*t+1-2*deg[j if pts[x][1]==-1 else i]
            assert w>0
            for e in tr:
                covers[e]+=w
    assert len(celltri)==N and all(len(v)==4 for v in celltri.values())
    assert byglobal==Counter({e:t for e in gl}) and len(picked)==3*L
    assert all(covers[e]==4*t for e in B) and all(0<covers[e]<4*t for e in Z)
    assert all(not (J[u]&J[v]) for u in B for v in J[u])
    for g in celltri.values():
        chosen = next(f for f in g if not picked.intersection(f))
        picked.update(chosen)
    assert len(picked)==3*(L+N)
    # Test the odd-cycle rank obstruction directly in every component.
    remaining = B.copy()
    components = 0
    while remaining:
        u = remaining.pop()
        values = {u:1}
        todo = [u]
        odd = False
        while todo:
            v = todo.pop()
            for f in rg[v]:
                if f in values:
                    odd |= values[v]==values[f]
                else:
                    values[f]=-values[v]
                    remaining.remove(f)
                    todo.append(f)
        axis = pts[u[0]].index(-1)
        labels = {e:position[e][axis] for e in values}
        assert odd and len(values)==n and set(labels.values())==set(range(n))
        assert {tuple(sorted((labels[e],labels[f]))) for e in values for f in rg[e]}==H
        components += 1
    assert components==4*n*t*t
    if cycle:
        S = set()
        for x,y in B:
            i,j,k,l = position[x,y]
            # The first diagonal is ac or bd'. Its omitted positions have the same parity.
            diag = (pts[x].index(-1)+pts[y].index(-1))%2==0
            if (i+j)%5 in ((0,2) if diag else (1,3)):
                S.add((x,y))
        assert len(S)==2*components and all(not J[u]&S for u in S)
        assert len(B)-len(S)==60*t*t
    print("graph", n, t, len(pts), len(E), 4*N+sum(byglobal.values()), len(picked)//3,
          len(Z), components, len(B)-len(S) if cycle else "no exact vc claim")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    small()
    base = [(i,(i+1)%5) for i in range(5)]
    graph(5,base,16,True)
    graph(5,base,21,True)
    graph(6,base+[(0,5)],24)
